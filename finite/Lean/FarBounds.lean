module

public import FarCoupling

@[expose] public section

/-! # Quantitative bounds on the residual high columns -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b x t : ℝ} {K R M i j : ℕ}

namespace TailData
variable (h : TailData a b K R M)
include h

lemma match_exp (hj : 3 ≤ j) (ht : 0 ≤ t)
    (e : ∀ i : ℕ, 0 < join (rows a b K R M) (totals a b K R M) i j → x ≤ i) :
    matchMass a b K R M j ≤ exp (a*(exp t-1) - x*t) := by
  have w := poissonTilt a t
  rw [exp_sub,le_div_iff₀ (exp_pos _),← w.tsum_eq,matchMass,← tsum_mul_right]
  apply ((h.match_sum hj).summable.mul_right (exp (x*t))).tsum_le_tsum _ w.summable
  intro i
  rw [mul_comm]
  by_cases p : 0 < join (rows a b K R M) (totals a b K R M) i j
  · exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (e i p) ht))
      (h.match_le i hj) p.le (exp_pos _).le
  exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (not_lt.mp p)).trans
    (mul_nonneg (exp_pos _).le (mass_nonneg h.pa.le _))

lemma match_tiny (hj : 3 ≤ j) : matchMass a b K R M j ≤ exp (-(a/2000)) := by
  have l : 0 < log (101/100) := log_pos (by norm_num)
  refine (h.match_exp hj l.le (x := 109/100*a)
    (fun i w => by linarith [h.outside w hj,h.large])).trans (exp_le_exp.mpr ?_)
  rw [exp_log (by norm_num)]
  have p := one_sub_inv_le_log_of_pos (show 0 < (101:ℝ)/100 by norm_num)
  norm_num at p
  linarith [mul_le_mul_of_nonneg_left p h.pa.le,h.pa]

lemma match_extreme (hj : 10000000 ≤ j) :
    matchMass a b K R M j ≤ exp (-(301*a)) := by
  refine (h.match_exp (by omega : 3 ≤ j) zero_le_one (x := 1000*a)
    (fun i w => (h.reach w hj).le)).trans (exp_le_exp.mpr ?_)
  have p : exp 1 ≤ 4 := by
    have e := exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
    nlinarith [exp_pos (1/2)]
  nlinarith [h.pa]

lemma match_control (hj : 3 ≤ j) (hm : j ≤ M) :
    matchMass a b K R M j ≤ 1/1000000 * mass b j := by
  have e : exp (-1000000) ≤ 1/1000000 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1000000])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e (mass_nonneg h.pb.le j))
  rcases le_total j 10000000 with r|r
  · refine (h.match_tiny hj).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.mass_small_lower r) (exp_pos _).le))
    rw [← exp_add,exp_le_exp]
    norm_num
    linarith [h.large]
  · have w : mass b M ≤ mass b j := by
      rw [mass_eq,mass_eq]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      rw [← Nat.sub_add_cancel hm]
      have f : b ≤ (j:ℝ) := by
        have : (3:ℝ) ≤ j := by exact_mod_cast hj
        linarith [h.high]
      exact expTerm_after_mode h.pb.le f (M-j)
    refine (h.match_extreme r).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (h.budget.trans w) (exp_pos _).le))
    rw [← exp_add,exp_le_exp]
    linarith [h.large]

lemma match_empty (hm : M < j) : matchMass a b K R M j = 0 := by
  unfold matchMass
  rw [← show (∑' _ : ℕ,(0:ℝ))=0 from tsum_zero]
  refine tsum_congr fun i => le_antisymm ?_ (overlap_nonneg ..)
  exact not_lt.mp fun e => hm.not_ge (h.finite_columns e)

lemma match_nonneg (hj : 3 ≤ j) : 0 ≤ matchMass a b K R M j := by
  rw [← (h.match_sum hj).tsum_eq]
  exact tsum_nonneg (fun _ => overlap_nonneg ..)

end TailData

end Closing
end FinitePoissonSplitting
