module

public import PoissonWindows

@[expose] public section

/-!
# Direct moment and error estimates for Poisson counts
-/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace UniversalPoisson
namespace Moments

def weight (r : ℝ≥0) (n : ℕ) : ℝ := Real.exp (-(r:ℝ)) * (r:ℝ)^n / n.factorial

theorem mass_one (r : ℝ≥0) : HasSum (weight r) 1 := hasSum_one_poissonMeasure r

theorem shift (r : ℝ≥0) (n : ℕ) :
    weight r (n+1) * ((n:ℝ)+1) = r * weight r n := by
  simp only [weight,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have ht : (0:ℝ) < n.factorial := by positivity
  field_simp

theorem first (r : ℝ≥0) : HasSum (fun n => weight r n * (n:ℝ)) (r:ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,mul_zero,sub_zero,Nat.cast_add,
    Nat.cast_one,shift]
  simpa only [mul_one] using (mass_one r).mul_left (r:ℝ)

theorem factorial_two (r : ℝ≥0) :
    HasSum (fun n => weight r n * (n:ℝ) * ((n:ℝ)-1)) ((r:ℝ)*(r:ℝ)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,mul_zero,zero_mul,sub_zero,Nat.cast_add,
    Nat.cast_one,shift,add_sub_cancel_right]
  simpa only [mul_assoc] using (first r).mul_left (r:ℝ)

theorem centered_square (r : ℝ≥0) :
    HasSum (fun n => weight r n * ((n:ℝ)-r)^2) (r:ℝ) := by
  have h := ((factorial_two r).add ((first r).mul_left (1-2*(r:ℝ)))).add
    ((mass_one r).mul_left ((r:ℝ)^2))
  rw [show (r:ℝ)*r+(1-2*(r:ℝ))*r+(r:ℝ)^2*1 = r by ring] at h
  exact h.congr_fun fun n => by ring

theorem scaled_square (r v : ℝ≥0) (hv : 0 < v) :
    HasSum (fun n => weight (r * v) n * ((n:ℝ)/v-r)^2) ((r:ℝ)/v) := by
  have hp : (0:ℝ) < v := hv
  have h := (centered_square (r*v)).mul_left ((v:ℝ)^2)⁻¹
  rw [NNReal.coe_mul,show ((v:ℝ)^2)⁻¹ * ((r:ℝ)*v) = (r:ℝ)/v by field_simp] at h
  refine h.congr_fun fun n => ?_
  field_simp

theorem lintegral_scaled_square (r v : ℝ≥0) (hv : 0 < v) :
    (∫⁻ n : ℕ, ENNReal.ofReal (((n:ℝ)/v-r)^2) ∂poissonMeasure (r*v)) =
      ENNReal.ofReal ((r:ℝ)/v) := by
  have h := scaled_square r v hv
  have hnn (n : ℕ) : 0 ≤ weight (r*v) n := by unfold weight; positivity
  have ht := ENNReal.ofReal_tsum_of_nonneg
    (fun n : ℕ => mul_nonneg (hnn n) (sq_nonneg ((n:ℝ)/v-r))) h.summable
  rw [h.tsum_eq] at ht
  rw [ht, poissonMeasure, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_smul_measure,lintegral_dirac, smul_eq_mul,ENNReal.ofReal_mul (hnn n)]
  rfl

end Moments
end UniversalPoisson
