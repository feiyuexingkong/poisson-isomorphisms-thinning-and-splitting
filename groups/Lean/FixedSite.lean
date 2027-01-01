module

public import Occupancy

@[expose] public section

/-!
# A uniform estimate for the occupancy of one specified site

Only the joint probabilities with the exceptional event are required
to agree across sites. The event need not be independent of any site.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

namespace Occupancy

variable {I Ω S : Type*} [Fintype I] {a b : ℝ} (r : Tilt a b) {X : Ω → I → Cloud S}
    {E : Set Ω}

def charge (X : Ω → I → Cloud S) (E : Set Ω) (i : I) (w : Ω) :=
  E.indicator (fun _ => r.d) w - (E ∩ {z | X z i ≠ ∅}).indicator (fun _ => r.t) w

lemma tangent (X : Ω → I → Cloud S) (E : Set Ω) (w : Ω) :
    (∑ i, charge r X E i w) + E.indicator (fun _ => (1 : ℝ)) w ≤ product r (X w) := by
  classical
  by_cases hw : w ∈ E
  · have e (i : I) : charge r X E i w = logWeight r (X w i) := by
      by_cases h : X w i = ∅ <;> simp [charge,logWeight,hw,h]
    rw [indicator_of_mem hw]
    simp only [e,product,weight,← Real.exp_sum]
    exact Real.add_one_le_exp _
  have e (i : I) : charge r X E i w = 0 := by simp [charge,hw]
  simp only [e,indicator_of_notMem hw,Finset.sum_const_zero,add_zero]
  exact Finset.prod_nonneg fun i _ => (weight_pos r (X w i)).le

variable [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {κ : Measure (Cloud S)} [IsProbabilityMeasure κ]

theorem fixed_site [Nonempty I] (p : MeasurePreserving X μ (Measure.pi fun _ => κ))
    (h : κ.real {∅} = Real.exp (-a)) (me : MeasurableSet E)
    (pe : μ.real E = Real.exp (-b * Fintype.card I))
    {q : ℝ} (sym : ∀ i, μ.real (E ∩ {w | X w i ≠ ∅}) = q) :
    (r.d / r.t) * μ.real E ≤ q := by
  have mi (i : I) : MeasurableSet (E ∩ {w | X w i ≠ ∅}) :=
    me.inter (((measurable_pi_apply i).comp p.measurable) (measurableSet_singleton _).compl)
  have ie := (integrable_const (μ := μ) r.d).indicator me
  have it (i) := (integrable_const (μ := μ) r.t).indicator (mi i)
  have iz := (integrable_const (μ := μ) (1:ℝ)).indicator me
  have ic (i) : Integrable (charge r X E i) μ := ie.sub (it i)
  have ec (i) : ∫ w, charge r X E i w ∂μ = μ.real E * r.d - q * r.t := by
    unfold charge
    rw [integral_sub ie (it i),integral_indicator_const _ me,integral_indicator_const _ (mi i),
      sym,smul_eq_mul,smul_eq_mul]
  have isum : Integrable (fun w => ∑ i, charge r X E i w) μ :=
    integrable_finsetSum _ fun i _ => ic i
  have le := (integral_mono (isum.add iz) (product_int r p.measurable) (tangent r X E)).trans
    (product_moment r p h)
  simp only [Pi.add_apply] at le
  rw [integral_add isum iz,integral_finsetSum _ (fun i _ => ic i),
    integral_indicator_const _ me,smul_eq_mul,mul_one,← pe] at le
  simp only [ec,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at le
  have n : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have w : μ.real E * r.d ≤ q * r.t := by
    by_contra! hq
    linarith [mul_pos n (sub_pos.mpr hq)]
  rw [div_mul_eq_mul_div,div_le_iff₀ r.pt,mul_comm]
  exact w

end Occupancy
end PoissonGroups
