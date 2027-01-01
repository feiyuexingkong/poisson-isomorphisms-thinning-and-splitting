module

public import IndependentFields

@[expose] public section

/-!
# Independence of all selected balls and the exterior

The indexing occurs only in this distributional description. The
geometric rules and their local computations use the sites themselves.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [ProperSpace E]
variable {H I : Type*} [MeasurableSpace H]
  {η : Measure E} {μ : Measure (Config E)} {a : ℝ≥0} {w : E} {r : ℝ}
  {g : I → Config E → E ≃ᵢ E} {A : Set (Config E)} {d : Config E → H}

def contents (w : E) (r : ℝ) (g : I → Config E → E ≃ᵢ E) (X : Config E) (i : I) :=
  readBall w r (g i) X

structure ProtectedFamily (η : Measure E) (w : E) (r : ℝ)
    (g : I → Config E → E ≃ᵢ E) (A : Set (Config E)) (d : Config E → H) : Prop where
  positive : η (closedBall w r) ≠ 0
  ma : MeasurableSet A
  md : Measurable d
  mc : ∀ i, Measurable (fun X => g i X w)
  mi : ∀ i, Measurable (fun p : Config E × E => (g i p.1).symm p.2)
  mp : ∀ i X, X ∈ A → MeasurePreserving (g i X).symm η η
  collar : ∀ i, Collar w r (g i) A
  disjoint : ∀ X ∈ A, Pairwise (Disjoint on (fun i => region (closedBall w r) (g i X)))
  stable : ∀ i, ∀ X ∈ A, ∀ Y, outsideEq (region (closedBall w r) (g i X)) X Y →
    Y ∈ A ∧ d Y = d X ∧ ∀ j, g j Y = g j X

namespace ProtectedFamily
variable (s : ProtectedFamily η w r g A d)
include s

lemma contents_meas : Measurable (contents w r g) :=
  Measurable.of_eval fun i => readBall_meas (s.mi i)

omit [BorelSpace E] [ProperSpace E] in
lemma outside_other {i j : I} (ne : j ≠ i) {X Y : Config E}
    (hx : X ∈ A) (hy : outsideEq (region (closedBall w r) (g i X)) X Y) :
    contents w r g Y j = contents w r g X j := by
  unfold contents readBall record
  rw [(s.stable _ _ hx _ hy).2.2 j]
  ext z
  rw [read_chart,read_chart]
  apply and_congr_left
  intro hz
  apply Iff.symm
  apply hy
  exact fun h => Set.disjoint_left.mp (s.disjoint X hx ne)
    ((region_mem _ _ _).mpr hz) h

variable [NullSingletonClass η] (P : Poisson η a μ) (full : ∀ᵐ X ∂μ, X ∈ A)
include P full

lemma cylinder {C : Set H} (mc : MeasurableSet C) (J : Finset I) (B : I → Set (Cloud E))
    (mb : ∀ i ∈ J, MeasurableSet (B i)) :
    μ (d ⁻¹' C ∩ contents w r g ⁻¹' Set.pi (J : Set I) B) =
      μ (d ⁻¹' C) * ∏ i ∈ J, process (onSet η (closedBall w r)) (a * η.real (closedBall w r)) (B i) := by
  classical
  let U (L : Finset I) := A ∩ (d ⁻¹' C ∩ contents w r g ⁻¹' Set.pi (L : Set I) B)
  have drop (L : Finset I) :
      μ (d ⁻¹' C ∩ contents w r g ⁻¹' Set.pi (L : Set I) B) = μ (U L) := by
    apply measure_congr
    filter_upwards [full] with X hx
    simp only [U,mem_inter_iff,hx,true_and]
  induction J using Finset.induction_on with
  | empty => simp [Set.pi]
  | @insert i J hi ih =>
    have m (j : I) (hj : j ∈ J) := mb j (Finset.mem_insert_of_mem hj)
    have mu : MeasurableSet (U J) := s.ma.inter ((s.md mc).inter
      (s.contents_meas (MeasurableSet.pi J.countable_toSet m)))
    have keep : Stable (closedBall w r) (g i) (U J) := by
      rintro X ⟨hx,hc,hb⟩ Y hy
      obtain ⟨hg,he,ho⟩ := s.stable i X hx Y hy
      refine ⟨⟨hg,?_,?_⟩,ho i⟩
      · rw [mem_preimage,he]
        exact hc
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact hi hj
      change contents w r g Y j ∈ B j
      rw [s.outside_other ne hx hy]
      exact hb j hj
    have eq : U (insert i J) = U J ∩ readBall w r (g i) ⁻¹' B i := by
      ext X
      simp only [U,mem_inter_iff,mem_preimage,Set.mem_pi,Finset.mem_coe,
        Finset.mem_insert,forall_eq_or_imp,contents]
      tauto
    have e := (drop J).symm.trans (ih m)
    have z := protected_law P s.positive mu (fun X hx => s.mp i X hx.1)
      keep (fun X hx => s.collar i X hx.1) (s.mc i) (s.mi i) (mb i (Finset.mem_insert_self _ _))
    rw [drop,eq,z,e,Finset.prod_insert hi]
    ac_rfl

theorem independent :
    MeasurePreserving (fun X => (d X,contents w r g X)) μ
      ((μ.map d).prod (Measure.infinitePi (fun _ =>
        process (onSet η (closedBall w r)) (a * η.real (closedBall w r))))) := by
  have := P.prob
  have := PoissonGroups.Config.inside_probability s.positive
    (P.finite _ isBounded_closedBall)
  have := process_probability (onSet η (closedBall w r))
    (show 0 ≤ (a : ℝ) * η.real (closedBall w r) by positivity)
  exact cylinder_product s.md s.contents_meas fun _ mc J B => s.cylinder P full mc J B

end ProtectedFamily
end Homogeneous
