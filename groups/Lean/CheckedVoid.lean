module

public import OriginalVoid
public import FilterCloud

@[expose] public section

/-!
# The void probability of one color, before reconstructing the configuration
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
variable {S : Scene η} {F : FrameFamily S} {r : ℝ}

namespace Layout
variable (p : Layout F r) {X Y : Config E} {q y : E}
variable [BorelSpace E] [ProperSpace E] {A B : Config E} {z : E} {V : Set (Cloud E)}

open UniversalPoisson.Codes (unitLaw)
open PoissonGroups.Binary (seeds unpack unpack_mp tape tape_meas decorate decorate_mp)
open PoissonGroups (avoid avoid_meas process_avoid)


open PoissonGroups.Labels (Draw)
variable {I : Type*} {w : I → ℝ} {v : ℝ≥0} (d : Draw w v) (i : I)

def checked (d : Draw w v) (i : I) (B : Set (E × ℝ)) :=
  {e : Outcome E | p.passes (d.pull i B) e.1 ∧ ∀ j, ∀ z ∈ (e.2 j).pts,
    (p.chartAt j e.1.1 z.1,z.2) ∉ B}

lemma checked_meas {U : Set (E × ℝ)} (m : MeasurableSet U) : MeasurableSet (p.checked d i U) := by
  have z : MeasurableSet {e : Outcome E | ∀ j, ∀ z ∈ (e.2 j).pts,
      (p.chartAt j e.1.1 z.1,z.2) ∉ U} := by
    have n (j : ℕ) : MeasurableSet {e : Outcome E | ∀ z ∈ (e.2 j).pts,
        (p.chartAt j e.1.1 z.1,z.2) ∉ U} := by
      have ma : Measurable (fun t : Outcome E × (E × ℝ) =>
        (p.chartAt j t.1.1.1 t.2.1,t.2.2)) :=
        (forward_meas F measurable_fst.fst.fst
          ((p.anchor_meas j).comp measurable_fst.fst.fst) measurable_snd.fst).prodMk
          measurable_snd.snd
      have k := Config.point_exists (P := fun t : Outcome E × (E × ℝ) =>
          (p.chartAt j t.1.1.1 t.2.1,t.2.2) ∈ U)
        (measurable_ofCloud.comp ((measurable_pi_apply j).comp measurable_snd))
        (m.preimage ma)
      convert k.compl using 1
      ext e
      simp [ofCloud]
    convert MeasurableSet.iInter n using 1
    ext e
    simp
  exact ((p.passes_meas (d.pull_meas i m)).preimage measurable_fst).inter z

def reduceInner (d : Draw w v) (i : I) (e : Outcome E) :=
  (e.1,filterCloud d i ∘ e.2)

lemma check_preimage (U : Set (E × ℝ)) :
    reduceInner d i ⁻¹' p.checked d i U = p.accepts (d.pull i U) := by
  ext e
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  let C := {z : E × ℝ | (p.chartAt j e.1.1 z.1,z.2) ∈ U}
  change filterCloud d i (e.2 j) ∈ avoid C ↔ _
  rw [← mem_preimage,filter_avoid]
  rfl

variable [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]
    {μ : Measure (Config E)} {a : ℝ≥0}

theorem checked_void (P : Poisson η v μ) (full : ∀ᵐ X ∂μ, X ∈ p.plentiful)
    (hv : 0 < v) (ha : 0 < a) (e : w i = a)
    {U : Set (E × ℝ)} (m : MeasurableSet U) (b : Horizontal U) :
    p.scoreLaw μ a (p.checked d i U) =
      ENNReal.ofReal (Real.exp (-(a:ℝ) * (η.prod unitLaw).real U)) := by
  have := P.prob
  have := (Measure.isProbabilityMeasure_map_iff p.exterior_meas.aemeasurable).mpr P.prob
  have := process_probability (p.refLaw.prod unitLaw) (p.mass_nonneg a.coe_nonneg)
  have := process_probability (p.refLaw.prod unitLaw) (p.mass_nonneg v.coe_nonneg)
  have x := NNReal.coe_pos.mpr hv
  have y : 0 < w i := e.symm ▸ NNReal.coe_pos.mpr ha
  have mp := filter_mp d i p.refLaw x y (measureReal_nonneg (μ := η) (s := closedBall p.w r))
  rw [e] at mp
  have h : MeasurePreserving (reduceInner d i) (p.scoreLaw μ v) (p.scoreLaw μ a) :=
    (MeasurePreserving.id _).prod (PoissonGroups.Binary.coords (I := ℕ) fun _ => mp)
  have sub : Horizontal (d.pull i U) := IsBounded.subset b (by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(t.1,d.mark t.2),ht.2,rfl⟩)
  have vol := label_volume (η := η) d i m x y
  rw [e] at vol
  rw [← h.measure_preimage (p.checked_meas d i m).nullMeasurableSet,p.check_preimage,
    p.original_void P full (d.pull_meas i m) sub,neg_mul,vol,neg_mul]

end Layout
end Homogeneous
