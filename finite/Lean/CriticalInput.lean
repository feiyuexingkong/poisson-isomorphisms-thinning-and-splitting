module

public import CriticalMargins

@[expose] public section

/-! # Checking the input totals at every integer -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b e : ℝ} {K R M i j n : ℕ}

namespace Ready
variable (h : Ready a b K R M)
include h

lemma local_zero (e : ℝ) :
    diag (localTable a b K R M e) 0 = mass (a+b) 0 := by
  have w := h.Klo
  have p : (0:ℕ) < K := by omega
  rw [diag]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,zero_add, Nat.sub_zero,
    localTable,axis,ite_eq_right p.ne,lowerEnd,ite_eq_left p,
    h.line_small (i := 0) (by norm_num;exact h.pa.le),lowerY,
    lowerZ_split e p,lag,gap,h.across_small (i := 0) (by norm_num;exact h.pa.le),flow_zero]
  ring

lemma local_early (e : ℝ) (hn : n+1 < K) :
    diag (free a b K R M) (n+1) + diag (localTable a b K R M e) (n+1) =
      mass (a+b) (n+1) := by
  rw [local_before a b R M e (show n ≤ K by omega),
    axis,ite_eq_right hn.ne,lowerEnd,ite_eq_left hn,
    lowerY,ite_eq_left hn,lag,lowerZ_split e hn,lowerZ_split e (show n < K by omega),
    lag,gap,gap]
  linarith [flow_step a b n,h.free_step n]

lemma local_key (e : ℝ) :
    diag (localTable a b K R M e) K = mass (a+b) K := by
  have w := h.Klo
  match K with
  | 0 | 1 => omega
  | i+2 =>
    rw [local_before a b R M e (show i+1 ≤ i+2 by omega),axis,ite_eq_left rfl,
      lag,control,ite_eq_right (by omega),ite_eq_left rfl,boundary,flow]
    linarith [poissonTail_succ (a+b) (i+2),poissonTail_succ (a+b) (i+3),
      poissonTail_succ a (i+2)]

lemma local_late (e : ℝ) :
    diag (localTable a b K R M e) (K+1) = mass (a+b) (K+1) := by
  have w := h.Klo
  rw [local_before a b R M e le_rfl,axis,ite_eq_right (show K+1≠K by omega),
    lowerEnd_off _ _ _ _ _ (by omega),zero_add]
  cases K with
  | zero => omega
  | succ k => exact final_control e rfl

lemma table_diag (n : ℕ) : diag (table a b K R M) n = mass (a+b) n := by
  unfold table
  rw [diag_add,diag_add,h.far_diag,upperInput]
  cases n with
  | zero =>
    rw [h.free_diag,ite_eq_right (by omega),h.local_zero]
    simp [h.core_initial (Nat.zero_le M)]
  | succ n =>
    by_cases x : K < n
    · rw [ite_eq_left (show K+2 ≤ n+1 by omega),h.local_after _ x,h.diag_off (by omega)]
      ring
    rw [ite_eq_right (show ¬K+2 ≤ n+1 by omega),add_zero]
    rcases lt_trichotomy (n+1) K with r|r|r
    · exact h.local_early _ r
    · rw [r,h.diag_off (by omega),zero_add,h.local_key]
    · rw [show n=K by omega,h.diag_off (by omega),zero_add,h.local_late]

lemma table_col (j : ℕ) : HasSum (fun i => table a b K R M i j) (mass b j) :=
  two_missing h.table_nonneg h.table_row h.table_diag h.table_fixed j

end Ready

end Closing
end FinitePoissonSplitting
