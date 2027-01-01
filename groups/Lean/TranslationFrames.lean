module

public import OrderedTriples
public import WindowLaws

@[expose] public section

/-!
# Translation frames and marked splitting on every metrized lcsc group
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
open PoissonGroups (Perm Tuple gcode gcode_stable gcode_meas groupCode)
namespace Triples
variable [Group E] [IsTopologicalGroup E] [IsIsometricSMul E E] [ProperSpace E]
  [BorelSpace E]


variable (η : Measure E) [η.IsHaarMeasure]

def translations : Scene η where
  o := 1
  moves := Set.range IsometryEquiv.mulLeft
  inv := by
    rintro _ ⟨g,rfl⟩
    refine ⟨g⁻¹,?_⟩
    ext x
    exact (IsometryEquiv.mulLeft g).injective
      ((mul_inv_cancel_left g x).trans ((IsometryEquiv.mulLeft g).apply_symm_apply x).symm)
  trans x := ⟨_,⟨x,rfl⟩,mul_one x⟩
  preserve := by rintro _ ⟨g,rfl⟩; exact measurePreserving_mul_left η g

omit [IsIsometricSMul E E] in
lemma positive (hnd : ¬ DiscreteTopology E) :
    iid η 3 {x | (∀ i, x i ∈ closedBall (1:E) 1) ∧ ofCloud (sample x) ∈ family} ≠ 0 := by
  have := PoissonGroups.haar_diffuse η hnd
  let A : Set E := closedBall 1 1
  have ha : η A ≠ 0 := (measure_closedBall_pos η _ zero_lt_one).ne'
  have fa : η A ≠ ∞ := isBounded_closedBall.measure_lt_top.ne
  have ma : MeasurableSet A := measurableSet_closedBall
  have m : MeasurableSet (Set.univ.pi (fun _ : Fin 3 => A)) :=
    MeasurableSet.univ_pi fun _ => ma
  have := PoissonGroups.Config.inside_probability ha fa
  have ok : ∀ᵐ x ∂iid (onSet η A) 3, (∀ i, x i ∈ A) ∧ ofCloud (sample x) ∈ family := by
    have hr : ∀ᵐ x ∂iid (onSet η A) 3, ∀ i, x i ∈ A := by
      rw [iid_onSet ha fa]
      apply ae_iff.mpr
      rw [smul_apply,smul_eq_mul,Measure.restrict_apply' m]
      apply mul_eq_zero_of_right
      rw [show {x : Tuple E 3 | ¬ ∀ i, x i ∈ A} ∩ Set.univ.pi (fun _ : Fin 3 => A) = ∅ by
        ext x; simp,measure_empty]
    filter_upwards [hr,ae_injective (onSet η A) 3,
      (groupCode (onSet η A) (le_refl 3)).distinct] with x h hx hi
    exact ⟨h,reorders hx hi h⟩
  intro z
  have bad : ∀ᵐ x ∂iid (onSet η A) 3,
      ¬ ((∀ i, x i ∈ A) ∧ ofCloud (sample x) ∈ family) := by
    rw [iid_onSet ha fa]
    apply ae_iff.mpr
    simp only [not_not]
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply' m]
    exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_left z)
  obtain ⟨_,h,n⟩ := (ok.and bad).exists
  exact n h

theorem frames (hnd : ¬ DiscreteTopology E) :
    Nonempty (FrameFamily (translations η)) := by
  obtain ⟨f,mf,hf⟩ := pick_unique (R := charts (E := E)) test unique
  have m : Measurable (fun Q => f Q 0) := (measurable_pi_apply _).comp mf
  refine ⟨⟨3,by decide,2,by norm_num,family,unique_graph (R := charts) test unique,?_,?_,?_,
    (fun Q => IsometryEquiv.mulLeft (f Q 0)),
    (m.comp measurable_fst).mul measurable_snd,
    (m.comp measurable_fst).inv.mul measurable_snd,
    (fun Q _ => ⟨_,rfl⟩),?_,?_,1,zero_lt_one,positive η hnd⟩⟩
  · rintro Q ⟨x,hx⟩
    rw [← hx.2.1]
    exact (sample x).pts.finite_toSet
  · rintro Q ⟨x,hx⟩
    rw [← hx.2.1]
    exact (Set.ncard_coe_finset _).trans (card_sample hx.1)
  · rintro Q ⟨x,hx⟩ y hy z hz
    obtain ⟨i,rfl⟩ := (member hx).mp hy
    obtain ⟨j,rfl⟩ := (member hx).mp hz
    exact hx.2.2.1 _ _
  · rintro Q ⟨x,hx⟩
    change f Q 0 * 1 ∈ Q.pts
    rw [mul_one,hf Q x hx]
    exact (member hx).mpr ⟨0,rfl⟩
  rintro _ ⟨g,rfl⟩ Q ⟨x,hx⟩
  have h := left g hx
  refine ⟨⟨_,h⟩,fun y => ?_⟩
  change f (carry (IsometryEquiv.mulLeft g) Q) 0 * y = g * (f Q 0 * y)
  rw [hf _ _ h,hf _ _ hx,mul_assoc]

theorem marked [NoncompactSpace E] (hnd : ¬ DiscreteTopology E)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    ∃ Y Z, MarkedPair (translations η) a b Y Z := by
  have := PoissonGroups.haar_diffuse η hnd
  obtain ⟨F⟩ := frames η hnd
  exact homogeneous F ha hb

end Triples
end Homogeneous
