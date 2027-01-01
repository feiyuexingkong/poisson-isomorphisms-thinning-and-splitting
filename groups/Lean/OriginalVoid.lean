module

public import RandomTest

@[expose] public section

/-!
# Marked avoidance for the original input with independent tapes
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [ProperSpace E]
variable {η : Measure E} {a : ℝ≥0} {μ : Measure (Config E)}
  {A B : Set E} {C D : Set (Config E)}


open UniversalPoisson.Codes (unitLaw)
open PoissonGroups.Binary (seeds tape tape_process)
open PoissonGroups (avoid avoid_meas process_avoid)

def Horizontal (U : Set (E × ℝ)) := IsBounded (Prod.fst '' U)

variable [IsFiniteMeasureOnCompacts η] {U : Set (E × ℝ)}

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
lemma Horizontal.base (o : E) (h : Horizontal U) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ U, z.1 ∈ closedBall o R := by
  obtain ⟨s,hs⟩ := IsBounded.subset_closedBall h o
  exact ⟨max s 1,by positivity,fun z hz =>
    closedBall_subset_closedBall (le_max_left _ _) (hs ⟨z,hz,rfl⟩)⟩

omit [BorelSpace E] in
lemma restrict_volume (m : MeasurableSet U) (ha : η A ≠ 0) (fa : η A ≠ ∞)
    (sub : ∀ z ∈ U, z.1 ∈ A) :
    (η.prod unitLaw).real U = η.real A * ((onSet η A).prod unitLaw).real U := by
  have h : U ⊆ A ×ˢ (univ : Set ℝ) := fun _ hz => ⟨sub _ hz,mem_univ _⟩
  have e : (η.restrict A).prod unitLaw = (η.prod unitLaw).restrict (A ×ˢ univ) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have p : (η A).toReal ≠ 0 := (ENNReal.toReal_pos ha fa).ne'
  rw [onSet,PoissonGroups.Config.inside,Measure.prod_smul_left,e,
    measureReal_def,measureReal_def,measureReal_def,smul_apply,smul_eq_mul,
    Measure.restrict_apply m,inter_eq_self_of_subset_left h,
    ENNReal.toReal_mul,ENNReal.toReal_inv,← mul_assoc,mul_inv_cancel₀ p,one_mul]

variable [NullSingletonClass η] (P : Poisson η a μ)
include P

theorem painted_window (m : MeasurableSet U) (ma : MeasurableSet A) (ba : IsBounded A)
    (ha : η A ≠ 0) (sub : ∀ z ∈ U, z.1 ∈ A) :
    (μ.prod (seeds ℕ)) {d | tape (cloud A ba d.1) d.2 ∈ avoid U} =
      ENNReal.ofReal (Real.exp (-(a:ℝ) * (η.prod unitLaw).real U)) := by
  have := P.prob
  have := PoissonGroups.Config.inside_probability ha (P.finite A ba)
  have mp := (tape_process (onSet η A) ((a:ℝ)*η.real A)).comp
    ((cloud_law P ma ba ha).prod (MeasurePreserving.id (seeds ℕ)))
  refine (mp.measure_preimage (avoid_meas m).nullMeasurableSet).trans ?_
  rw [process_avoid (mul_nonneg a.coe_nonneg measureReal_nonneg) m,neg_mul,mul_assoc,
    ← restrict_volume m ha (P.finite _ ba) sub,neg_mul]

namespace Layout
variable {S : Scene η} {F : FrameFamily S} {r : ℝ} (p : Layout F r)
  [η.IsOpenPosMeasure]

theorem original_void (h : ∀ᵐ X ∂μ, X ∈ p.plentiful)
    (m : MeasurableSet U) (b : Horizontal U) :
    p.scoreLaw μ a (p.accepts U) =
      ENNReal.ofReal (Real.exp (-(a:ℝ) * (η.prod unitLaw).real U)) := by
  obtain ⟨R,hr,sub⟩ := b.base S.o
  have ha := (measure_closedBall_pos η S.o hr).ne'
  have hp := painted_window P m measurableSet_closedBall isBounded_closedBall ha sub
  have mp := p.random_law P h
  have h1 := p.accepts_meas m
  have h2 : MeasurableSet {d : Config E × (ℕ → ℝ) |
      tape (cloud (closedBall S.o R) isBounded_closedBall d.1) d.2 ∈ avoid U} :=
    (avoid_meas m).preimage (PoissonGroups.Binary.tape_meas.comp
      (((measurable_cloud measurableSet_closedBall isBounded_closedBall).comp
        measurable_fst).prodMk measurable_snd))
  rw [← hp,← mp.measure_preimage h1.nullMeasurableSet,Measure.prod_apply (mp.measurable h1),
    Measure.prod_apply h2]
  exact lintegral_congr_ae (h.mono fun _ hx => p.conditional_test hx m isBounded_closedBall sub)

end Layout
end Homogeneous
