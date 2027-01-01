module

public import CloudAvoid
public import WindowSample

@[expose] public section

/-! # From void probabilities to finite cloud distributions -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Rain
open Config

open FinitePoissonSplitting
open PoissonGroups (avoid avoid_meas process_avoid avoidClass avoid_pi avoid_generate)
open Metric

section
open IIDCloud
variable {S : Type*} [MeasurableSpace S]



lemma process_card (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    [MeasurableEq S] (a : ℝ) (k : ℕ) :
    process ν a (Cloud.card ⁻¹' {k}) = ENNReal.ofReal (Real.exp (-a) * expTerm a k) := by
  have me := measurable_card (S := S) (measurableSet_singleton k)
  have he (n : ℕ) :
      ((iid ν n).map sample) (Cloud.card ⁻¹' {k}) = if n=k then 1 else 0 := by
    rw [Measure.map_apply measurable_sample me]
    split
    · next h =>
      have e : sample ⁻¹' (Cloud.card ⁻¹' {k}) =ᵐ[iid ν n] univ := by
        filter_upwards [ae_injective ν n] with x hx
        simp [card_sample hx,h]
      rw [measure_congr e,measure_univ]
    · next h =>
      have e : sample ⁻¹' (Cloud.card ⁻¹' {k}) =ᵐ[iid ν n] ∅ := by
        filter_upwards [ae_injective ν n] with x hx
        simp [card_sample hx,h]
      rw [measure_congr e,measure_empty]
  rw [process,Measure.sum_apply _ me,tsum_eq_single k]
  · rw [smul_apply,smul_eq_mul,he,ite_eq_left rfl,mul_one]
  · intro n hn
    rw [smul_apply,smul_eq_mul,he,ite_eq_right hn,mul_zero]

end

variable {E : Type*} [MeasurableSpace E] {η : Measure E} {A B : Set E}

theorem normalized_size (h : η A ≠ 0) (f : η A ≠ ∞) (mb : MeasurableSet B) :
    η.real (A ∩ B) = η.real A * (normalized η A).real B := by
  have e : (η A).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨h,f⟩
  rw [measureReal_def,measureReal_def,measureReal_def,normalized,smul_apply,
    Measure.restrict_apply mb,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,inter_comm,
    ← mul_assoc,mul_inv_cancel₀ e,one_mul]

variable [MetricSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    {a : ℝ≥0} {μ : Measure (Config E)}

def VoidLaw (η : Measure E) (a : ℝ≥0) (μ : Measure (Config E)) :=
  ∀ U : Set E, MeasurableSet U → IsBounded U →
    μ (miss U) = ENNReal.ofReal (Real.exp (-(a:ℝ)*η.real U))

theorem cloud_process [NullSingletonClass η] [IsProbabilityMeasure μ] (v : VoidLaw η a μ)
    (m : MeasurableSet A) (b : IsBounded A) (h : η A ≠ 0) (f : η A ≠ ∞) :
    μ.map (cloud A b) = process (normalized η A) ((a:ℝ)*η.real A) := by
  have := normalized_probability h f
  have : NullSingletonClass (normalized η A) := by
    constructor
    intro z
    rw [normalized,smul_apply,smul_eq_mul,Measure.restrict_apply (measurableSet_singleton _),
      measure_mono_null inter_subset_left (measure_singleton z),mul_zero]
  have p := mul_nonneg a.coe_nonneg (measureReal_nonneg (μ := η) (s := A))
  have := process_probability (normalized η A) p
  have : IsProbabilityMeasure (μ.map (cloud A b)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_cloud m b).aemeasurable).mpr inferInstance
  refine ext_of_generate_finite (avoidClass E) avoid_generate avoid_pi ?_ (by simp)
  rintro _ ⟨U,hU,rfl⟩
  have e : cloud A b ⁻¹' avoid U = miss (A ∩ U) := by
    ext x
    simp only [mem_preimage,avoid,mem_ofPred_eq,mem_cloud,in_miss,eq_empty_iff_forall_notMem,
      mem_inter_iff]
    grind
  rw [Measure.map_apply (measurable_cloud m b) (avoid_meas hU),e,
    v _ (m.inter hU) (b.subset inter_subset_left),process_avoid p hU,
    normalized_size h f hU,← mul_assoc,neg_mul]

end UniversalPoisson.Rain
