module

public import FreeCross
public import GainBounds

@[expose] public section

/-! # Slack estimates and variation of the long columns -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b : ℝ} {K R M i j : ℕ}

namespace Ready
variable (h : Ready a b K R M)
include h

lemma line_ge (i : ℕ) : 0 ≤ line a b K R M i :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (h.rate_ge _) (relative_ge h.pa _ _ _)

lemma across_ge (i : ℕ) : 0 ≤ across a b K R M i :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (h.rate_ge _)
    (Finset.sum_nonneg fun _ _ => relative_ge h.pa _ _ _)

lemma across_bound (i : ℕ) : across a b K R M i ≤ 42/100 := by
  refine le_trans ?_ h.budget_sum
  apply Finset.sum_le_sum
  intro j hj
  have e := Finset.mem_range.mp hj
  rw [budget,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (h.rate_ge j)
  have w : (∑ _k ∈ Finset.range j, rise j) = j * rise j := by simp
  rw [← w]
  refine Finset.sum_le_sum fun k hk => ?_
  have q := Finset.mem_range.mp hk
  exact (h.relative_le i (show k+1 ≤ M by omega)).trans (rise_le q)

lemma line_bound (i : ℕ) : line a b K R M i ≤ 11/100 := by
  have v (j : ℕ) (hj : j ∈ Finset.range (M+1)) :
      rate a b K R M j * relative a K i j ≤ budget a b K R M j /4 +
        (if j = 1 then 1/1000 else 0) := by
    have r := mul_le_mul_of_nonneg_left
      (h.relative_le i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (h.rate_ge j)
    by_cases l : 4 ≤ j
    · have w : (4:ℝ) ≤ j := by exact_mod_cast l
      rw [ite_eq_right (show j ≠ 1 by omega),budget]
      linarith [mul_le_mul_of_nonneg_right w
        (mul_nonneg (h.rate_ge j) (rise_pos j).le)]
    by_cases p : j = 1
    · subst j
      rw [ite_eq_left rfl]
      norm_num [rise] at r
      linarith [h.rate_single,h.budget_pos 1]
    simp [rate,p,l,budget]
  have e := Finset.sum_le_sum v
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (show 1 < M+1 by have := h.Mthree;omega))] at e
  unfold line
  linarith [h.budget_sum]

lemma across_step (i : ℕ) :
    |across a b K R M (i+1) - across a b K R M i| ≤ 1/2000 := by
  have v (j : ℕ) (hj : j ∈ Finset.range (M+1)) :
      |rate a b K R M j * (∑ k ∈ Finset.range j, relative a K (i+1) (k+1)) -
       rate a b K R M j * (∑ k ∈ Finset.range j, relative a K i (k+1))| ≤
        budget a b K R M j * (1/1000) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (h.rate_ge j),← Finset.sum_sub_distrib]
    have e : budget a b K R M j * (1/1000) =
        rate a b K R M j * ∑ _ ∈ Finset.range j, 1/1000 * rise j := by
      simp [budget]
      ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (h.rate_ge j)
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
    intro k hk
    have g := Finset.mem_range.mp hk
    exact (h.relative_step i (show k+1 ≤ M by have := Finset.mem_range.mp hj;omega)).trans
      (mul_le_mul_of_nonneg_left (rise_le g) (by norm_num))
  rw [across,across,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum v).trans ?_)
  rw [← Finset.sum_mul]
  linarith [h.budget_sum]

end Ready

end Closing
end FinitePoissonSplitting
