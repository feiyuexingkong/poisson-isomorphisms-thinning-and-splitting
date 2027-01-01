module

public import CloudProcess

@[expose] public section

/-! # Poisson counts including zero-volume test sets -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Rain
open Config

open FinitePoissonSplitting
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
  {η : Measure E} [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]
  {a : ℝ≥0} {μ : Measure (Config E)}

theorem poisson_of_void (p : IsProbabilityMeasure μ) (v : VoidLaw η a μ) :
    Poisson η a μ := by
  refine ⟨p,fun _ b => b.measure_lt_top.ne,fun _ => Config.measurable_count,?_⟩
  intro U hu bu
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply (Config.measurable_count hu bu) (measurableSet_singleton _),
    poissonMeasure_singleton,NNReal.coe_mul,mul_div_assoc]
  change μ (count U ⁻¹' {k}) = ENNReal.ofReal
    (Real.exp (-((a:ℝ)*η.real U)) * expTerm ((a:ℝ)*η.real U) k)
  by_cases hs : η U = 0
  · have full : μ (count U ⁻¹' {0}) = 1 := by
      rw [← show miss U = count U ⁻¹' {0} from Set.ext fun x => in_miss_iff x bu,v U hu bu]
      simp [measureReal_def,hs]
    by_cases hk : k = 0
    · rw [hk,full]
      simp [measureReal_def,hs]
    have hz := (prob_compl_eq_zero_iff
      ((Config.measurable_count hu bu) (measurableSet_singleton 0))).mpr full
    have h0 : μ (count U ⁻¹' {k}) = 0 := by
      refine measure_mono_null ?_ hz
      intro X hx hx'
      exact hk (hx.symm.trans hx')
    simp [h0,expTerm,measureReal_def,hs,zero_pow hk]
  have f := bu.measure_lt_top (μ := η)
  have := normalized_probability hs f.ne
  have : NullSingletonClass (normalized η U) := by
    constructor
    intro z
    rw [normalized,smul_apply,smul_eq_mul,Measure.restrict_apply (measurableSet_singleton _),
      measure_mono_null inter_subset_left (measure_singleton z),mul_zero]
  have e : count U = IIDCloud.Cloud.card ∘ cloud U bu :=
    funext fun x => (card_cloud bu x).symm
  rw [e,preimage_comp,← Measure.map_apply (measurable_cloud hu bu)
    (IIDCloud.measurable_card (measurableSet_singleton _)),cloud_process v hu bu hs f.ne,process_card]

end UniversalPoisson.Rain
