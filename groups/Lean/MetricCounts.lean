module

public import AmbientLaw

@[expose] public section

/-!
# Equivalence of the metric and relatively compact window conventions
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


abbrev Simple := PoissonGroups.Config E

omit [MeasurableSpace E] [BorelSpace E] in
lemma relatively_bounded (A : Set E) : PoissonGroups.Config.bounded A ↔ IsBounded A := by
  constructor
  · rintro ⟨K,hk,h⟩
    exact hk.isBounded.subset h
  exact fun h => ⟨closure A,h.isCompact_closure,subset_closure⟩

def toSimple (X : Config E) : Simple (E := E) :=
  ⟨X.pts,fun _ h => X.locallyFinite _ h.isBounded⟩

def toMetric (X : Simple (E := E)) : Config E :=
  ⟨X.pts,fun _ h => ((relatively_bounded _).mpr h).finite X⟩

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
lemma simple_avoid (A : Set E) : toSimple ⁻¹' PoissonGroups.Config.miss A = miss A := by
  ext X
  simp [PoissonGroups.Config.miss,in_miss,toSimple,eq_empty_iff_forall_notMem]

omit [MeasurableSpace E] [BorelSpace E] in
lemma metric_avoid (A : Set E) : toMetric ⁻¹' miss A = PoissonGroups.Config.miss A := by
  ext X
  simp [PoissonGroups.Config.miss,in_miss,toMetric,eq_empty_iff_forall_notMem]

omit [BorelSpace E] in
lemma toSimple_meas : Measurable (toSimple (E := E)) := by
  apply measurable_generateFrom (s := PoissonGroups.Config.generators E)
  rintro _ ⟨U,mu,bu,rfl⟩
  rw [simple_avoid]
  exact measurable_miss mu ((relatively_bounded _).mp bu)

omit [BorelSpace E] in
lemma toMetric_meas : Measurable (toMetric (E := E)) := by
  apply measurable_generateFrom (s := generators E)
  rintro _ ⟨U,mu,bu,rfl⟩
  rw [metric_avoid]
  exact PoissonGroups.Config.miss_meas mu ((relatively_bounded _).mpr bu)

def simpleEquiv : Config E ≃ᵐ Simple (E := E) :=
  ⟨⟨toSimple,toMetric,fun _ => rfl,fun _ => rfl⟩,toSimple_meas,toMetric_meas⟩

omit [BorelSpace E] in
theorem simple_of_metric (P : Poisson η a μ) :
    PoissonGroups.Config.Poisson η a (μ.map toSimple) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff toSimple_meas.aemeasurable).mpr P.prob,?_⟩
  intro U mu bu
  rw [Measure.map_apply toSimple_meas (PoissonGroups.Config.miss_meas mu bu),simple_avoid]
  exact P.avoid mu ((relatively_bounded _).mp bu)

def VoidLaw (η : Measure E) (a : ℝ≥0) (μ : Measure (Config E)) :=
  ∀ U : Set E, MeasurableSet U → IsBounded U →
    μ (miss U) = ENNReal.ofReal (Real.exp (-(a:ℝ)*η.real U))

variable [NullSingletonClass η] [IsFiniteMeasureOnCompacts η]

theorem poisson_of_void (hp : IsProbabilityMeasure μ) (h : VoidLaw η a μ) :
    Poisson η a μ := by
  have k : PoissonGroups.Config.Poisson η a (μ.map toSimple) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff toSimple_meas.aemeasurable).mpr hp,?_⟩
    intro U mu bu
    rw [Measure.map_apply toSimple_meas (PoissonGroups.Config.miss_meas mu bu),simple_avoid]
    exact h U mu ((relatively_bounded _).mp bu)
  refine ⟨hp,fun _ b => b.measure_lt_top.ne,fun _ => Config.measurable_count,?_⟩
  intro U mu bu
  refine Measure.ext_of_singleton fun n => ?_
  have b := (relatively_bounded U).mpr bu
  have m := PoissonGroups.Config.measurable_count mu b
  have e := k.count_law a.coe_nonneg U mu b n
  rw [Measure.map_apply toSimple_meas (m (measurableSet_singleton _))] at e
  rw [Measure.map_apply (Config.measurable_count mu bu) (measurableSet_singleton _),
    ProbabilityTheory.poissonMeasure_singleton,NNReal.coe_mul,mul_div_assoc]
  exact e

theorem metric_of_simple {ν : Measure (Simple (E := E))}
    (h : PoissonGroups.Config.Poisson η a ν) : Poisson η a (ν.map toMetric) := by
  refine poisson_of_void ((Measure.isProbabilityMeasure_map_iff toMetric_meas.aemeasurable).mpr
    h.probability) ?_
  intro U mu bu
  rw [Measure.map_apply toMetric_meas (measurable_miss mu bu),metric_avoid]
  exact h.void U mu ((relatively_bounded _).mpr bu)

end Homogeneous
