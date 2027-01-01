module

public import AwayTable
public import TrialPrices

@[expose] public section

/-! # Uniform trial slack from the ratio of Poisson count masses -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Completion


variable {a b t ε v x : ℝ} {i : ℕ}

lemma ratio_gap (ha : 0 < a) (hb : 0 < b) (e : v ≤ exp x)
    (h : (i:ℝ)*log ((a+b)/a) + x ≤ b) :
    v * expTerm (a+b) i ≤ target a b i := by
  let q := (a+b)/a
  have p : 0 < q := by unfold q; positivity
  have w : v * q^i ≤ exp b := by
    calc
      _ ≤ exp x * q^i := mul_le_mul_of_nonneg_right e (by positivity)
      _ = exp ((i:ℝ)*log q+x) := by
        rw [exp_add,← log_pow,exp_log (by positivity),mul_comm]
      _ ≤ _ := exp_le_exp.mpr h
  have c : expTerm (a+b) i = q^i * expTerm a i := by
    unfold expTerm q
    rw [div_pow]
    field_simp
  rw [target,c,← mul_assoc]
  exact mul_le_mul_of_nonneg_right w (expTerm_pos ha _).le

lemma log_ratio (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    (i:ℝ)*log ((a+b)/a) ≤ i*b/a := by
  have e : (a+b)/a - 1 = b/a := by field_simp; ring
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((log_le_sub_one_of_pos (by positivity)).trans_eq e) (by positivity)

lemma low_ratio (ha : 0 < a) (hb : 5/4 < b) (hi : (i:ℝ) ≤ a/4) :
    21/10 * expTerm (a+b) i ≤ target a b i := by
  have p : 0 < b := by linarith
  apply ratio_gap ha p (x := 15/16)
  · rw [show (15:ℝ)/16 = 15/32+15/32 by norm_num,exp_add]
    nlinarith [add_one_le_exp (15/32)]
  · have h : (i:ℝ)*b/a ≤ b/4 := (div_le_iff₀ ha).mpr (by nlinarith)
    linarith [log_ratio ha p i]

lemma before_ratio (ha : 0 < a) (hb : 5/4 < b) (hi : (i:ℝ)+1 ≤ a) :
    (1+4*(1/(4*a))) * expTerm (a+b) i ≤ target a b i := by
  have p : 0 < b := by linarith
  apply ratio_gap ha p (x := 1/a)
  · rw [show 1+4*(1/(4*a)) = 1/a+1 by field_simp; ring]
    exact add_one_le_exp _
  · refine (add_le_add_left (log_ratio ha p i) _).trans ?_
    rw [← add_div,div_le_iff₀ ha]
    nlinarith

lemma column_log (ha : 100000000 ≤ a) (hb : 1 ≤ b) (hab : b ≤ a)
    (hi : (i:ℝ) ≤ max b 9) : (i:ℝ)*log ((b+a)/b)+a/6 ≤ a := by
  have p : 0 < b := by linarith
  have q : 0 < a := by linarith
  let x := √((b+a)/b)
  have px : 0 < x := sqrt_pos.mpr (by positivity)
  have hx : x^2 = (b+a)/b := sq_sqrt (by positivity)
  have e : b*x^2 = b+a := by rw [hx]; field_simp
  have f := log_le_sub_one_of_pos px
  have h : 0 ≤ log x  := log_nonneg (by
    have z : 1 ≤ x^2 := (mul_le_mul_iff_right₀ p).mp (by linarith)
    nlinarith)
  rw [← hx,log_pow]
  push_cast
  rcases le_max_iff.mp hi with u|u
  · have k : 2*(x-1) ≤ (5/6)*(x^2-1) := by
      have t : 2 ≤ x^2 := (mul_le_mul_iff_right₀ p).mp (by linarith)
      have z : 7/5 ≤ x := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ 5*x-7 by linarith)]
    linarith [mul_le_mul_of_nonneg_right u h,mul_le_mul_of_nonneg_left k p.le,
      mul_le_mul_of_nonneg_left f p.le]
  · have k : x^2 ≤ 1+a := by nlinarith [mul_le_mul_of_nonneg_right hb q.le]
    have m : 18*(x-1) ≤ (5/6)*a := by nlinarith [sq_nonneg (x-18)]
    linarith [mul_le_mul_of_nonneg_right u h]

lemma column_ratio (ha : 100000000 ≤ a) (hb : 1 ≤ b) (hab : b ≤ a)
    (hi : (i:ℝ) ≤ max b 9) : (1+4*a) * expTerm (a+b) i ≤ target b a i := by
  rw [add_comm a b]
  apply ratio_gap (by linarith) (by linarith) _ (column_log ha hb hab hi)
  have p : 0 < a := by linarith
  have h := exp_square (x := a/12) (by positivity)
  rw [show 2*(a/12) = a/6 by ring] at h
  nlinarith

end Completion
end FinitePoissonSplitting
