module

public import CriticalInput

@[expose] public section

/-! # Endpoint support and the only row allowed to saturate its budget -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


open Roles
variable {a b e : ℝ} {K R M i j n : ℕ}

namespace Ready
variable (h : Ready a b K R M)
include h

lemma far_early (hi : i < K) (j : ℕ) : far a b K R M i j = 0 := by
  have w := h.far_row i
  rw [upperRows,ite_eq_left hi] at w
  exact le_antisymm ((w.summable.le_tsum j (fun _ _ => h.far_nonneg _ _)).trans_eq w.tsum_eq)
    (h.far_nonneg _ _)

lemma right_off (hj : 0 < j) (x : j ≠ 2) (y : j ≠ 3) : table a b K R M 0 j = 0 := by
  have f := h.free_row 0
  rw [h.line_small (by norm_num;exact h.pa.le),zero_mul] at f
  have u : free a b K R M 0 j = 0 := le_antisymm
    ((f.summable.le_tsum j (fun _ _ => h.free_pos _ _)).trans_eq f.tsum_eq) (h.free_pos _ _)
  rw [table,u,h.far_early (show 0 < K by linarith [h.Klo]),zero_add,zero_add]
  by_cases w : j = 1
  · subst j; rfl
  exact local_off _ _ _ _ _ _ _ (by omega)

lemma table_single : table a b K R M 1 0 = mass (a+b) 1 := by
  simpa [diag,Finset.sum_range_succ,h.right_off (j := 1) (by decide) (by decide) (by decide)]
    using h.table_diag 1

lemma law : TableLaw (mass (a+b)) (mass a) (mass b) (table a b K R M) :=
  ⟨mass_summable _,mass_summable _,mass_summable _,h.table_nonneg,h.table_row,
    h.table_col,h.table_diag,Or.inr h.table_single⟩

lemma left_late (hi : K < i) : table a b K R M i 0 = 0 := by
  rw [h.table_axis,axis,ite_eq_right hi.ne',lowerEnd_off _ _ _ _ _ hi.le]

lemma left_last : table a b K R M K 0 = mass a K - boundary a b K := by
  rw [h.table_axis,axis,ite_eq_left rfl]

lemma last_cell (hj : 0 < j) (e : j ≠ 2) : table a b K R M K j = 0 := by
  have y : far a b K R M K j = 0 := by
    by_cases w : j = 1
    · subst j
      rw [h.far_single,upperSingles,ite_eq_right (lt_irrefl _)]
    have k := h.Klt
    rw [far,bank,foldRow_small a (show K < R by omega),zero_mul,add_zero]
    apply le_antisymm _ (overlap_nonneg ..)
    apply not_lt.mp
    intro t
    have p := h.outside (i := K) (j := j) t (by omega)
    linarith [h.key.2,h.high,h.large]
  rw [table,y,add_zero,free,core,ramp_off h.pa (show K ≤ K+j+5 by omega),
    mul_zero,mul_zero,zero_add]
  by_cases w : j = 1
  · subst j; rfl
  by_cases u : j = 3
  · subst j; exact lowerZ_off _ _ _ _ _ le_rfl
  exact local_off _ _ _ _ _ _ _ (by omega)

lemma reserve_cell : 1/2*mass a K ≤ table a b K R M (K+1) 1 := by
  rw [table,h.far_single,localTable,add_zero]
  exact h.first_required.trans (le_add_of_nonneg_left (h.free_pos _ _))

lemma second_lower (hi : i < K) :
    3/100 * mass a i ≤ table a b K R M i 2 := by
  rw [table,localTable]
  exact (h.lowerY_bound h.adjust_ok hi).trans (le_add_of_nonneg_left
    (add_nonneg (h.free_pos _ _) (h.far_nonneg _ _)))

lemma third_lower (hi : i+2 < K) :
    18/100 * mass a i ≤ table a b K R M i 3 := by
  rw [table,localTable]
  exact (h.third_bounds h.adjust_ok hi).1.trans (le_add_of_nonneg_left
    (add_nonneg (h.free_pos _ _) (h.far_nonneg _ _)))

end Ready

end Closing
end FinitePoissonSplitting
