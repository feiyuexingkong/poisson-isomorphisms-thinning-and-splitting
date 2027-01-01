module

public import ExpTerms
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Slack for endpoint corrections

Apply `log t ≤ t - 1` at the square root of the ratio. This leaves
a square, large enough to cover both trials in a proper cell.
-/

open Real FinitePoissonSplitting
noncomputable section
namespace PoissonGroups

/-- Numerical assumptions for moving the axis associated to mean `c`.
The other mean is `d`. -/
structure Scale (c d : ℝ) : Prop where
  cmin : 9 ≤ c
  dmin : 9 ≤ d
  gap : 9 * c ≤ d^2

variable {c d : ℝ}

lemma Scale.cpos (h : Scale c d) : 0 < c := by linarith [h.cmin]
lemma Scale.dpos (h : Scale c d) : 0 < d := by linarith [h.dmin]

lemma Scale.log_gap (h : Scale c d) :
    c * log ((c+d)/c) + 3/2 ≤ d := by
  have hc := h.cpos
  have hd := h.dpos
  let x := √((c+d)/c)
  have hx : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hs : x^2 = (c+d)/c := Real.sq_sqrt (by positivity)
  have hx' : c*x^2 = c+d := by rw [hs]; field_simp
  have htop : c*(x+1)^2 ≤ 4*c + 2*d := by
    nlinarith [mul_nonneg hc.le (sq_nonneg (x-1))]
  have bot : 3/2 ≤ c*(x-1)^2 := by
    by_contra! hlt
    have lt := mul_lt_mul_of_pos_right hlt (by positivity : 0 < c*(x+1)^2)
    have eq : c*(x-1)^2 * (c*(x+1)^2) = d^2 := by
      calc
        _ = (c*x^2 - c)^2 := by ring
        _ = _ := by rw [hx']; ring
    rw [eq] at lt
    nlinarith [h.gap,h.dmin]
  rw [← hs,Real.log_pow]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hc.le]

/-- Endpoint mass can only occur in a row with more than three times
the mass of its input diagonal. -/
theorem Scale.endpoint_gap (h : Scale c d) {n : ℕ} (hn : (n:ℝ) ≤ c) :
    3 * expTerm (c+d) n < exp d * expTerm c n := by
  have hc := h.cpos
  have hd := h.dpos
  let q := (c+d)/c
  have hq : 1 ≤ q := (le_div_iff₀ hc).mpr (by linarith)
  have logq := Real.log_nonneg hq
  have small : 3 < exp (3/2) := by
    rw [show (3:ℝ)/2 = 3/4+3/4 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp (3/4)]
  have gap : 3 * q^n < exp d := by
    calc
      _ < exp (3/2) * q^n := mul_lt_mul_of_pos_right small (by positivity)
      _ = exp (3/2 + n * log q) := by
        rw [Real.exp_add,← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ exp d := Real.exp_le_exp.mpr (by
        have bound : c * log q + 3/2 ≤ d := h.log_gap
        nlinarith)
  have eq : expTerm (c+d) n = q^n * expTerm c n := by
    unfold expTerm q
    rw [div_pow]
    field_simp
  rw [eq,← mul_assoc]
  exact mul_lt_mul_of_pos_right gap (expTerm_pos hc _)

end PoissonGroups
