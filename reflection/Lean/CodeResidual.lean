module

public import CodeKernel
public import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section

/-! # Independent uniform noise makes the conditional record law atomless -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


open ProbabilityTheory UniversalPoisson.Codes
open scoped ProbabilityTheory

/-- Re-assign the parameters in a null set to a fixed good parameter. The
result is still a version of the same kernel, now diffuse at every parameter. -/
lemma diffuse_version (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (K : Kernel ℝ E) [IsMarkovKernel K]
    (hd : ∀ᵐ t ∂ν, NullSingletonClass (K t)) :
    ∃ J : Kernel ℝ E, IsMarkovKernel J ∧ (∀ t, NullSingletonClass (J t)) ∧ J =ᵐ[ν] K := by
  classical
  let B := {t | ¬ NullSingletonClass (K t)}
  let N := toMeasurable ν B
  have mn : MeasurableSet N := measurableSet_toMeasurable ν B
  have zn : ν N = 0 := (measure_toMeasurable B).trans (ae_iff.mp hd)
  have good (t : ℝ) (ht : t ∉ N) : NullSingletonClass (K t) := by
    by_contra h
    exact ht (subset_toMeasurable ν B (show t ∈ B from h))
  have aeG : ∀ᵐ t ∂ν, t ∉ N := by simpa [ae_iff] using zn
  obtain ⟨u,hu⟩ := aeG.exists
  let a : ℝ → ℝ := N.piecewise (fun _ => u) id
  have ma : Measurable a := Measurable.piecewise mn measurable_const measurable_id
  refine ⟨K.comap a ma,inferInstance,fun t => good (a t) ?_,?_⟩
  · by_cases ht : t ∈ N <;> simp [a,ht,hu]
  · filter_upwards [aeG] with t ht
    simp [a,ht]

variable [StandardBorelSpace E] [Nonempty E] {μ : Measure E} [IsProbabilityMeasure μ]
    {s u : E → ℝ}

/-- An independent, measurable uniform statistic of the same record supplies
a certificate of diffuseness of its conditional distribution given the total. -/
lemma residual_diffuse (ms : Measurable s) (mu : Measurable u)
    (h : μ.map (fun x => (s x,u x)) = (μ.map s).prod unitLaw) :
    ∀ᵐ t ∂μ.map s, NullSingletonClass (condDistrib id s μ t) := by
  have eq : condDistrib u s μ =ᵐ[μ.map s] Kernel.const ℝ unitLaw := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable ms mu
    rw [Measure.compProd_const,h]
  have cp : condDistrib u s μ =ᵐ[μ.map s] (condDistrib id s μ).map u :=
    condDistrib_comp ms.aemeasurable measurable_id.aemeasurable mu
  filter_upwards [cp.symm.trans eq] with t ht
  rw [Kernel.map_apply _ mu,Kernel.const_apply] at ht
  constructor
  intro x
  have hzero : (condDistrib id s μ t) (u ⁻¹' {u x}) = 0 := by
    rw [← Measure.map_apply mu (measurableSet_singleton _),ht,measure_singleton]
  exact measure_mono_null (singleton_subset_iff.mpr (show u x ∈ ({u x} : Set ℝ) from rfl)) hzero

/-- This version disintegrates the genuine joint law and is diffuse even
away from the support of the total. -/
lemma residual_kernel (ms : Measurable s) (mu : Measurable u)
    (h : μ.map (fun x => (s x,u x)) = (μ.map s).prod unitLaw) :
    ∃ K : Kernel ℝ E, IsMarkovKernel K ∧ (∀ t, NullSingletonClass (K t)) ∧
      (μ.map s) ⊗ₘ K = μ.map (fun x => (s x,x)) := by
  let : IsProbabilityMeasure (μ.map s) := by
    constructor
    rw [Measure.map_apply ms .univ,preimage_univ,measure_univ]
  obtain ⟨K,m,d,e⟩ := diffuse_version (μ.map s) (condDistrib id s μ)
    (residual_diffuse ms mu h)
  refine ⟨K,m,d,?_⟩
  rw [Measure.compProd_congr e,compProd_map_condDistrib ms.aemeasurable measurable_id.aemeasurable]
  rfl

end RenewalSymmetry.Segment
