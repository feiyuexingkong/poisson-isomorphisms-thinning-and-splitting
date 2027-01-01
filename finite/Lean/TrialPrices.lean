module

public import TrialCost

@[expose] public section

/-! # Trial prices away from and near the final admissible integer -/
open MeasureTheory Set Filter Function Real
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Completion


open Roles

variable {i : ℕ} {p q u v r : ℝ}

lemma off_price (h : ¬ (0 < u ∧ u < p)) : price i p q u = 0 := by
  simp [price,fraction,need,h]

lemma cheap (hi : 0 < i) (hp : 0 < p) (hv : 0 < v) (hc : p ≤ v * (q-p)) :
    p ≤ q ∧ price i p q u ≤ v := by
  have h : 0 < q-p := pos_of_mul_pos_right (hp.trans_le hc) hv.le
  have w : p ≤ q := (sub_pos.mp h).le
  refine ⟨w,?_⟩
  by_cases e : 0 < u ∧ u < p
  · refine (price_bound hi e.1 e.2 w).trans
      ((div_le_iff₀ (sub_pos.mpr (e.2.trans_le w))).mpr ?_)
    exact hc.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left e.2.le _) hv.le)
  rw [off_price e]
  exact hv.le

lemma near_price (hr : 0 < r) (h : r ≤ 1/10)
    (hq : (1+4*r)*p ≤ q) (hw : (u/p)^rounds i ≤ r) :
    price i p q u ≤ 1-r := by
  by_cases e : 0 < u ∧ u < p
  · have pq : (1+4*r)*(p-u) ≤ q-u := by nlinarith [e.1]
    have n : 0 < p-u := sub_pos.mpr e.2
    have c : 0 < q-u := (mul_pos (by positivity) n).trans_le pq
    have l : 1 ≤ (1-r) * ((1+4*r)*(1-r)) := by
      nlinarith [mul_le_mul_of_nonneg_right h hr.le,pow_nonneg hr.le 3]
    rw [price_formula e.1 e.2,div_le_iff₀ (mul_pos c (by linarith))]
    calc
      _ ≤ (1-r)*((1+4*r)*(1-r))*(p-u) := le_mul_of_one_le_left n.le l
      _ = (1-r)*((1+4*r)*(p-u)*(1-r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul pq (by linarith) (by linarith) c.le) (by linarith)
  rw [off_price e]
  linarith

lemma exp_square {x : ℝ} (hx : 0 ≤ x) : x^2 ≤ exp (2*x) := by
  rw [two_mul,exp_add,sq]
  have e : x ≤ exp x := by linarith [add_one_le_exp x]
  exact mul_le_mul e e hx (exp_pos _).le

lemma failure_bound {a : ℝ} (ha : 100000000 ≤ a) (hi : a/4 ≤ i)
    (hl : 0 ≤ v) (hv : v ≤ 99/100) :
    v^rounds i ≤ 1/(4*a) := by
  have p : 0 < a := by linarith
  have t : v ≤ exp (-(1/100)) := by linarith [add_one_le_exp (-(1/100))]
  have h : i ≤ 2*rounds i := by unfold rounds; omega
  have e : (i:ℝ) ≤ 2*rounds i := by exact_mod_cast h
  refine (pow_le_pow_left₀ hl t _).trans ?_
  rw [← exp_natCast_mul,mul_neg,exp_neg,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  refine le_trans ?_ ((exp_square (x := a/1600) (by positivity)).trans
    (exp_le_exp.mpr (by linarith)))
  nlinarith [mul_le_mul_of_nonneg_right ha p.le]

lemma small_price (hi : 0 < i) (hp : 0 < p) (hc : 21/10*p ≤ q) :
    p ≤ q ∧ price i p q u ≤ 10/11 :=
  cheap hi hp (by norm_num) (by linarith)

end Completion
end FinitePoissonSplitting
