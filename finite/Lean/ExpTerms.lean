module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Exponential weights before Poisson normalization. -/
open Real
noncomputable section
namespace FinitePoissonSplitting

def expTerm (a : ℝ) (i : ℕ) := a ^ i / i.factorial

@[simp] theorem expTerm_zero (a : ℝ) : expTerm a 0 = 1 := by simp [expTerm]

@[simp] theorem expTerm_one (a : ℝ) : expTerm a 1 = a := by simp [expTerm]

theorem expTerm_pos {a : ℝ} (ha : 0 < a) (i : ℕ) : 0 < expTerm a i := by
  unfold expTerm
  positivity

theorem expTerm_nonneg {a : ℝ} (ha : 0 ≤ a) (i : ℕ) : 0 ≤ expTerm a i := by
  unfold expTerm
  positivity

theorem expTerm_hasSum (a : ℝ) : HasSum (expTerm a) (exp a) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp a

theorem expTerm_summable (a : ℝ) : Summable (expTerm a) := (expTerm_hasSum a).summable

theorem expTerm_succ (a : ℝ) (n : ℕ) :
    (n+1 : ℝ) * expTerm a (n+1) = a * expTerm a n := by
  rw [expTerm, expTerm, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem expTerm_add (a b : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), expTerm a i * expTerm b (n-i) = expTerm (a+b) n := by
  unfold expTerm
  rw [add_pow, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have e : (n.choose i : ℝ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hi))
  rw [← div_eq_mul_inv]
  apply (eq_div_iff (show (n.factorial : ℝ) ≠ 0 by positivity)).mpr
  rw [← e]
  field_simp

end FinitePoissonSplitting
