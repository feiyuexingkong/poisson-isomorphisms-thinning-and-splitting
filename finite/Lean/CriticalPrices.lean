module

public import CriticalCost
public import CellCredit

@[expose] public section

/-! # Row and column trial prices at the critical threshold -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


open Roles
variable {a b v : ℝ} {K R M i j : ℕ}

lemma last_cost {p q u : ℝ} (hq : p ≤ q)
    (hw : (u/p)^rounds i ≤ 1/20) : Roles.price i p q u ≤ 11/10 := by
  by_cases e : 0 < u ∧ u < p
  · have c : 0 < q-u := sub_pos.mpr (e.2.trans_le hq)
    rw [price_formula e.1 e.2,div_le_iff₀ (mul_pos c (show 0 < 1-(u/p)^rounds i by linarith))]
    linarith [mul_le_mul_of_nonneg_left hw c.le]
  rw [Completion.off_price e]
  norm_num

namespace Ready
variable (h : Ready a b K R M)
include h

lemma covered : Covered (mass (a+b)) (mass a) (rowEnd (table a b K R M)) := by
  intro i _ hi _
  exact h.dominates (le_of_not_gt fun u => hi.ne' (h.left_late u))

lemma row_price (hi : 0 < i) (v : i < K) :
    Roles.price i (mass (a+b) i) (mass a i) (table a b K R M i 0) ≤ 1 := by
  rcases le_total (i:ℝ) (a/4) with e|e
  · exact (h.small_price hi e _).trans (by norm_num)
  have g := h.negligible e (h.law.row_fraction i).1 (h.retention e v.le)
  have p := h.pa
  exact (Completion.near_price (by positivity : 0 < 1/(4*a))
    ((div_le_iff₀ (by positivity)).mpr (by linarith [h.large]))
    (h.strict_before v) g).trans (sub_le_self _ (by positivity))

lemma last_price :
    Roles.price K (mass (a+b) K) (mass a K) (table a b K R M K 0) ≤ 11/10 := by
  have u : a/4 ≤ (K:ℝ) := by linarith [h.key.1,h.large]
  have g := h.negligible u (h.law.row_fraction K).1 (h.retention u le_rfl)
  have p := h.pa
  exact last_cost (h.dominates le_rfl) (g.trans
    ((div_le_iff₀ (by positivity)).mpr (by linarith [h.large])))

lemma fourth_capacity (hj : j = 2 ∨ j = 3) :
    mass (a+b) j ≤ 1/11 * table a b K R M 4 j := by
  have u : mass a 2 ≤ mass a 3 := by
    have e := mass_succ a 2
    norm_num at e
    nlinarith [h.large,mass_pos h.pa 2]
  have v : 1000 * mass a 3 ≤ mass a 4 := by
    have e := mass_succ a 3
    norm_num at e
    nlinarith [h.large,mass_pos h.pa 3]
  have w := h.Klo
  rcases hj with rfl|rfl
  · linarith [h.second_lower (i := 4) (by omega),h.dominates (i := 2) (by omega),
      mass_nonneg h.pa.le 4]
  · linarith [h.third_lower (i := 4) (by omega),h.dominates (i := 3) (by omega),
      mass_nonneg h.pa.le 4]

lemma fourth_fee (hj : 0 < j) :
    need (mass (a+b) j) (table a b K R M 0 j) /
      chance (table a b K R M 0 j / mass (a+b) j) j ≤
      1/11 * table a b K R M 4 j := by
  by_cases e : j = 2 ∨ j = 3
  · exact (fee_min hj (h.input_pos j)).trans (h.fourth_capacity e)
  rw [h.right_off hj (not_or.mp e).1 (not_or.mp e).2,need,ite_eq_right
    (show ¬(0 < (0:ℝ) ∧ 0 < mass (a+b) j) by simp),zero_div]
  exact mul_nonneg (by norm_num) (h.table_nonneg _ _)

end Ready

end Closing
end FinitePoissonSplitting
