module

public import Adjust

@[expose] public section

/-! # The remaining cells on the zero, two and three axes -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


def axis (a b : ℝ) (K R M : ℕ) (e : ℝ) (i : ℕ) :=
  if i = K then mass a K - boundary a b K else lowerEnd a b K R M e i

def localTable (a b : ℝ) (K R M : ℕ) (e : ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => axis a b K R M e i
  | 1 => 0
  | 2 => lowerY a b K R M e i
  | 3 => lowerZ a b K R M e i
  | _+4 => 0

def table (a b : ℝ) (K R M : ℕ) : Table :=
  fun i j => free a b K R M i j + far a b K R M i j +
    localTable a b K R M (adjust a b K R M) i j

variable {a b e : ℝ} {K R M i j n : ℕ}

lemma local_off (a b : ℝ) (K R M : ℕ) (e : ℝ) (i : ℕ) (hj : 4 ≤ j) :
    localTable a b K R M e i j = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm]
  rfl

lemma local_row (a b : ℝ) (K R M : ℕ) (e : ℝ) (i : ℕ) :
    HasSum (localTable a b K R M e i) (axis a b K R M e i +
      lowerY a b K R M e i + lowerZ a b K R M e i) := by
  have h : HasSum (localTable a b K R M e i)
      (∑ j ∈ Finset.range 4, localTable a b K R M e i j) :=
    hasSum_sum_of_ne_finset_zero fun j hj => local_off _ _ _ _ _ _ _
      (not_lt.mp (mt Finset.mem_range.mpr hj))
  simpa [Finset.sum_range_succ,localTable] using h

lemma local_diag (a b : ℝ) (K R M : ℕ) (e : ℝ) (n : ℕ) :
    diag (localTable a b K R M e) (n+1) = axis a b K R M e (n+1) +
      lag (lowerY a b K R M e) n + lag (lag (lowerZ a b K R M e)) n := by
  rw [← diag_flip,diag]
  match n with
  | 0 | 1 => simp [Finset.sum_range_succ,localTable,lag]
  | n+2 =>
    rw [Finset.sum_range_succ',Finset.sum_range_succ',Finset.sum_range_succ',
      Finset.sum_range_succ']
    have z : (∑ i ∈ Finset.range n, localTable a b K R M e (n+2+1-(i+4)) (i+4)) = 0 :=
      Finset.sum_eq_zero fun _ _ => rfl
    rw [z]
    simp only [Nat.sub_zero,show n+2+1-3=n by omega,show n+2+1-2=n+1 by omega,localTable,lag]
    ring

lemma local_before (a b : ℝ) {K : ℕ} (R M : ℕ) (e : ℝ) (hn : n ≤ K) :
    diag (localTable a b K R M e) (n+1) =
    axis a b K R M e (n+1) + lag (control a b K R M e) n := by
  rw [local_diag,add_assoc]
  cases n with
  | zero => simp [lag]
  | succ n =>
    rw [lag,lag,lag,Ready.lowerY_split e (show n < K by omega)]

namespace Ready
variable (h : Ready a b K R M)
include h

lemma local_after (e : ℝ) (hn : K < n) : diag (localTable a b K R M e) (n+1) = 0 := by
  rw [local_diag,axis,ite_eq_right (show n+1≠K by omega),lowerEnd_off _ _ _ _ _ (by omega)]
  match n with
  | 0 | 1 => have := h.Klo; omega
  | i+2 =>
    rw [lag,lag,lag,h.lowerZ_support e (by omega),lowerY_off _ _ _ _ _ (by omega)]
    ring

lemma local_nonneg (he : |e| ≤ 8/1000) (i j : ℕ) :
    0 ≤ localTable a b K R M e i j := by
  match j with
  | 0 =>
    rw [localTable,axis]
    split
    · linarith [h.boundary_size.2,mass_nonneg h.pa.le K]
    exact h.lowerEnd_pos he i
  | 1 => exact le_rfl
  | 2 =>
    rcases lt_or_ge i K with y|y
    · exact (mul_nonneg (by norm_num) (mass_nonneg h.pa.le _)).trans (h.lowerY_bound he y)
    rw [localTable,lowerY_off _ _ _ _ _ y]
  | 3 =>
    rw [localTable]
    rcases lt_trichotomy (i+2) K with y|y|y
    · linarith [(h.third_bounds he y).1,mass_nonneg h.pa.le i]
    · linarith [(h.third_penultimate he y).1,mass_nonneg h.pa.le i]
    rw [h.lowerZ_support e (by omega)]
  | _+4 => exact le_rfl

lemma table_nonneg (i j : ℕ) : 0 ≤ table a b K R M i j :=
  add_nonneg (add_nonneg (h.free_pos i j) (h.far_nonneg i j)) (h.local_nonneg h.adjust_ok i j)

end Ready

end Closing
end FinitePoissonSplitting
