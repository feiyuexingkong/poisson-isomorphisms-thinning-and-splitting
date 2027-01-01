module

public import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Cut

/-- Joint law of the span and the second length in a pair of gaps. -/
def spanAndPart (P Q : Measure ℝ) :=
  (P.prod Q).map fun x => (x.1+x.2,x.2)

variable {P Q : Measure ℝ}

lemma span_ac (p : P ≪ volume) (q : Q ≪ volume) :
    spanAndPart P Q ≪ (volume : Measure ℝ).prod (volume : Measure ℝ) := by
  have h := (p.prod q).map (show Measurable (fun x : ℝ × ℝ => (x.1+x.2,x.2)) by fun_prop)
  rw [(measurePreserving_add_prod (volume : Measure ℝ) volume).map_eq] at h
  exact h

instance [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (spanAndPart P Q) := by
  constructor
  rw [spanAndPart, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]

/-- Conditioning a pair on the retained total length leaves an atomless
split coordinate, even for densities with zeros or unbounded peaks. -/
lemma conditional_ac {J : Measure (ℝ × ℝ)} [IsFiniteMeasure J]
    (h : J ≪ (volume : Measure ℝ).prod (volume : Measure ℝ)) :
    ∀ᵐ s ∂J.fst, J.condKernel s ≪ volume := by
  obtain ⟨V,_,hv,vh⟩ := exists_isFiniteMeasure_absolutelyContinuous (volume : Measure ℝ)
  have hc : J.fst ⊗ₘ J.condKernel ≪ V ⊗ₘ Kernel.const ℝ V := by
    rw [J.disintegrate J.condKernel,Measure.compProd_const]
    exact h.trans (hv.prod hv)
  exact hc.kernel_of_compProd.mono fun _ hs => hs.trans vh

lemma clean_kernel {J : Measure (ℝ × ℝ)} [IsFiniteMeasure J]
    (h : J ≪ (volume : Measure ℝ).prod (volume : Measure ℝ))
    (P : Measure ℝ) [IsProbabilityMeasure P] [NullSingletonClass P] :
    ∃ K : Kernel ℝ ℝ, IsMarkovKernel K ∧ (∀ s, NullSingletonClass (K s)) ∧
      J.fst ⊗ₘ K = J := by
  classical
  obtain ⟨N,hn,hnm,hn0⟩ := exists_measurable_superset_of_null (ae_iff.mp (conditional_ac h))
  let K := Kernel.piecewise hnm (Kernel.const ℝ P) J.condKernel
  have good (s : ℝ) (hs : s ∉ N) : J.condKernel s ≪ volume := by
    by_contra aux
    exact hs (hn aux)
  have k (s : ℝ) : K s = if s ∈ N then P else J.condKernel s := by
    simp [K,Kernel.piecewise_apply]
  have km : IsMarkovKernel K := by
    constructor
    intro s
    rw [k]
    split <;> infer_instance
  refine ⟨K, km, ?_, ?_⟩
  · intro s
    rw [k]
    split
    · infer_instance
    · rename_i hs
      exact ⟨fun x => good s hs (measure_singleton x)⟩
  · have ha : ⇑K =ᵐ[J.fst] ⇑J.condKernel := by
      have outside : ∀ᵐ x ∂J.fst, x ∉ N := by rw [ae_iff]; simpa using hn0
      filter_upwards [outside] with s hs
      rw [k,ite_eq_right hs]
    rw [Measure.compProd_congr ha,J.disintegrate J.condKernel]

end RenewalSymmetry.Cut
