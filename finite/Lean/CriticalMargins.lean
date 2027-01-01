module

public import ThreeCells
public import TableClosure

@[expose] public section

/-! # The first projection and all fixed columns -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b e : ℝ} {K R M i j n : ℕ}

namespace Ready
variable (h : Ready a b K R M)
include h

lemma table_row (i : ℕ) : HasSum (table a b K R M i) (mass a i) := by
  let u := adjust a b K R M
  have g := ((h.free_row i).add (h.far_row i)).add (local_row a b K R M u i)
  have eq : line a b K R M i * mass a i + upperRows a b K i +
      (axis a b K R M u i + lowerY a b K R M u i + lowerZ a b K R M u i) = mass a i := by
    rw [upperRows,axis]
    rcases lt_trichotomy i K with w|w|w
    · rw [ite_eq_left w,ite_eq_right w.ne,lowerEnd,ite_eq_left w]
      ring
    · subst i
      rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,ite_eq_left rfl,h.line_off (by omega),
        lowerY_off _ _ _ _ _ le_rfl,lowerZ_off _ _ _ _ _ le_rfl]
      ring
    · rw [ite_eq_right w.not_gt,ite_eq_right w.ne',ite_eq_right w.ne',h.line_off (by omega),
        lowerY_off _ _ _ _ _ w.le,lowerZ_off _ _ _ _ _ w.le,lowerEnd_off _ _ _ _ _ w.le]
      ring
  rw [eq] at g
  exact g

lemma far_singles :
    HasSum (fun i => far a b K R M i 1) (mass b 1 - V a b) := by
  have f : HasSum (fun i => far a b K R M (i+(K+1)) 1) (∑' i, deficit a b i) := by
    refine (deficit_summable h.pa h.pb).hasSum.congr_fun fun i => ?_
    rw [h.far_single,upperSingles,ite_eq_left (by omega),deficit,
      ← h.cutoff_eq,Nat.add_comm i (K+1)]
  have g := (hasSum_nat_add_iff (f := fun i => far a b K R M i 1) (K+1)).mp f
  have w : ∑ i ∈ Finset.range (K+1),far a b K R M i 1 = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [h.far_single,upperSingles,ite_eq_right (by have := Finset.mem_range.mp hi;omega)]
  rw [w,add_zero] at g
  rw [V,mass_eq,expTerm_one,mul_comm (exp (-b)),sub_sub_cancel]
  exact g

lemma table_fixed (j : ℕ) (p : j ≠ 0) (q : j ≠ 2) :
    HasSum (fun i => table a b K R M i j) (mass b j) := by
  by_cases u : j = 1
  · subst j
    have f := h.free_singles.add h.far_singles
    rw [show V a b + (mass b 1 - V a b) = mass b 1 by ring] at f
    refine f.congr_fun fun i => ?_
    simp [table,localTable]
  by_cases v : j = 3
  · subst j
    refine h.third_closed.congr_fun fun i => ?_
    simp [table,localTable,free,rate,add_comm]
  refine (h.residual_cols (j := j) (by omega)).congr_fun fun i => ?_
  rw [table,local_off _ _ _ _ _ _ _ (by omega),add_zero]

lemma table_axis (i : ℕ) : table a b K R M i 0 = axis a b K R M (adjust a b K R M) i := by
  simp [table,localTable,h.far_zero,free,rate]

end Ready

end Closing
end FinitePoissonSplitting
