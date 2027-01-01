module

public import Provisional

@[expose] public section

/-! # The interior third column and its distance from one fifth -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b e : ℝ} {K R M i : ℕ}

lemma back_mass (ha : 0 < a) (i : ℕ) :
    (((i+1:ℕ):ℝ)/a) * mass a (i+1) = mass a i := by
  rw [Nat.cast_add_one,div_mul_eq_mul_div,mass_succ,mul_div_cancel_left₀ _ ha.ne']

namespace Ready
variable (h : Ready a b K R M)
include h

lemma third_first (e : ℝ) :
    lowerZ a b K R M e 0 = (1/5-e)*mass a 0 := by
  have y := h.Klo
  rw [lowerZ_split e (show 0 < K by omega),lag,gap_eq h.pa,control,ite_eq_left (by omega),
    provisional,Nat.cast_zero,zero_div,add_zero,div_one]
  ring

lemma third_next (e : ℝ) (hi : i+1+2 < K) :
    lowerZ a b K R M e (i+1) =
    (1/5-e+(provisional a b K R M (i+1) - provisional a b K R M i-e)*
      (((i+1:ℕ):ℝ)/a)) * mass a (i+1) := by
  rw [lowerZ_split e (show i+1 < K by omega),lag,gap_eq h.pa,control,
    ite_eq_left hi,control,ite_eq_left (show i+2 < K by omega),
    ← back_mass h.pa i]
  linear_combination -mass a (i+1) * h.provisional_eq (i+1)

lemma third_base (hi : i+2 < K) :
    198/1000 * mass a i ≤ lowerZ a b K R M 0 i ∧
    lowerZ a b K R M 0 i ≤ 202/1000 * mass a i := by
  cases i with
  | zero =>
    rw [h.third_first]
    constructor <;> linarith [mass_nonneg h.pa.le 0]
  | succ i =>
    rw [h.third_next 0 hi]
    have w := abs_le.mp (h.provisional_step (i := i) (by omega))
    have r : 0 ≤ ((i+1:ℕ):ℝ)/a := div_nonneg (Nat.cast_nonneg _) h.pa.le
    have t := h.t_le (i := i+1) (by omega)
    constructor <;> apply mul_le_mul_of_nonneg_right _ (mass_nonneg h.pa.le _)
    all_goals linarith [mul_le_mul_of_nonneg_right w.1 r,mul_le_mul_of_nonneg_right w.2 r]

lemma third_change (e : ℝ) (hi : i+2 < K) :
    lowerZ a b K R M e i = lowerZ a b K R M 0 i -
    e * ((1+(i:ℝ)/a) * mass a i) := by
  cases i with
  | zero =>
    rw [h.third_first,h.third_first,Nat.cast_zero,zero_div]
    ring
  | succ i =>
    rw [h.third_next e hi,h.third_next 0 hi]
    ring

lemma third_bounds (he : |e| ≤ 8/1000) (hi : i+2 < K) :
    18/100 * mass a i ≤ lowerZ a b K R M e i ∧
    lowerZ a b K R M e i ≤ 22/100 * mass a i := by
  obtain ⟨l,u⟩ := h.third_base hi
  have r : 0 ≤ (i:ℝ)/a := div_nonneg (Nat.cast_nonneg _) h.pa.le
  have t := h.t_le (i := i) (by omega)
  have g : |e*(1+(i:ℝ)/a)| ≤ 18/1000 := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1+(i:ℝ)/a)]
    exact (mul_le_mul_of_nonneg_right he (by linarith)).trans (by linarith)
  have p := mass_nonneg h.pa.le i
  rw [h.third_change e hi]
  constructor <;> linarith [mul_le_mul_of_nonneg_right (abs_le.mp g).1 p,
    mul_le_mul_of_nonneg_right (abs_le.mp g).2 p]

lemma third_lag (he : |e| ≤ 8/1000) (hi : i+2 ≤ K) :
    18/100 * ((i:ℝ)/a) * mass a i ≤ lag (lowerZ a b K R M e) i ∧
    lag (lowerZ a b K R M e) i ≤ 22/100 * ((i:ℝ)/a) * mass a i := by
  cases i with
  | zero => simp [lag]
  | succ i =>
    rw [lag,mul_assoc,mul_assoc,back_mass h.pa]
    exact h.third_bounds he (by omega)

end Ready

end Closing
end FinitePoissonSplitting
