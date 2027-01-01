module

public import TailMoves
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! # An infinite adjustment with a fixed cutoff at two -/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Lower

def due (c : ℝ) (i : ℕ) := if 3 ≤ i then expTail c i else 0

def adjust (c : ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => due c (i+1) - due c i
  | 1 => due c i - due c (i+2)
  | 2 => due c (i+2) - due c (i+1)
  | _ + 3 => 0

lemma adjust_right (c : ℝ) (i : ℕ) {j : ℕ} (hj : 3 ≤ j) : adjust c i j = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm]
  rfl

lemma adjust_row (c : ℝ) (i : ℕ) : HasSum (adjust c i) 0 := by
  have h : HasSum (adjust c i) (∑ j ∈ Finset.range 3, adjust c i j) :=
    hasSum_sum_of_ne_finset_zero (fun _ hj => adjust_right _ _ (not_lt.mp
      (mt Finset.mem_range.mpr hj)))
  have eq : (∑ j ∈ Finset.range 3, adjust c i j) = 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,zero_add,adjust]
    ring
  rwa [eq] at h

variable {c : ℝ}

lemma adjust_col (hc : 0 < c) (uc : c < 4) (j : ℕ) : HasSum (fun i => adjust c i j) 0 := by
  have h : Summable (due c) := by
    rw [← summable_nat_add_iff 4]
    refine ((summable_nat_add_iff 4).mpr (charge_summable hc)).congr fun i => ?_
    have u : (4:ℝ) ≤ ((i+4:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [charge,ite_eq_left (uc.trans_le u),due,ite_eq_left (by omega)]
  let q := ∑' i, due c i
  have sub {f : ℕ → ℝ} (hs : HasSum f q) (z : f 0 = 0) :
      HasSum (fun i => f (i+1)) q := by
    have eq := hs.summable.tsum_eq_zero_add
    rw [z,zero_add,hs.tsum_eq] at eq
    rw [eq]
    exact ((summable_nat_add_iff 1).mpr hs.summable).hasSum
  have h1 := sub h.hasSum rfl
  have h2 := sub h1 rfl
  match j with
  | 0 => rw [← sub_self q]; exact h1.sub h.hasSum
  | 1 => rw [← sub_self q]; exact h.hasSum.sub h2
  | 2 => rw [← sub_self q]; exact h2.sub h1
  | _ + 3 => exact hasSum_zero

lemma adjust_diag (c : ℝ) (n : ℕ) : diag (adjust c) n = 0 := by
  rw [← diag_flip,diag]
  match n with
  | 0 | 1 => norm_num [Finset.sum_range_succ, adjust,due]
  | n + 2 =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : (∑ i ∈ Finset.range n, adjust c (n+2-(i+3)) (i+3)) = 0 :=
      Finset.sum_eq_zero fun _ _ => rfl
    rw [hz]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, show n+2-1=n+1 by omega, adjust]
    ring

lemma adjust_hi (c : ℝ) {i : ℕ} (h : 3 ≤ i) :
    adjust c i 0 = -expTerm c i ∧
    adjust c i 1 = expTerm c i + expTerm c (i+1) ∧
    adjust c i 2 = -expTerm c (i+1) := by
  simp only [adjust,due,ite_eq_left h,ite_eq_left (show 3 ≤ i+1 by omega),
    ite_eq_left (show 3 ≤ i+2 by omega),expTail_step c i,expTail_step c (i+1)]
  constructor
  · ring
  constructor <;> ring

def move (b d : ℝ) : Table
  | 0,1 => -b
  | 0,2 => b
  | 1,0 => b
  | 1,2 => -b
  | 2,0 => -b
  | 2,1 => b
  | 2,2 => -d
  | 3,3 => -d
  | 1,4 => -d/2
  | 4,1 => -d/2
  | 1,3 => d/2
  | 3,1 => d/2
  | 3,2 => d/2
  | 2,3 => d/2
  | 2,4 => d/2
  | 4,2 => d/2
  | _,_ => 0

variable (b d : ℝ)

lemma move_left {i : ℕ} (hi : 4 < i) (j : ℕ) : move b d i j = 0 := by
  unfold move
  split <;> first | rfl | omega

lemma move_right (i : ℕ) {j : ℕ} (hj : 4 < j) : move b d i j = 0 := by
  unfold move
  split <;> first | rfl | omega

lemma move_row (i : ℕ) : HasSum (move b d i) 0 := by
  have h : HasSum (move b d i) (∑ j ∈ Finset.range 5, move b d i j) :=
    hasSum_sum_of_ne_finset_zero (fun _ hj => move_right _ _ _ (not_lt.mp
      (mt Finset.mem_range.mpr hj)))
  have q : (∑ j ∈ Finset.range 5, move b d i j) = 0 := by
    by_cases l : 4 < i
    · exact Finset.sum_eq_zero fun _ _ => move_left _ _ l _
    push Not at l
    interval_cases i <;> norm_num [Finset.sum_range_succ,move] <;> ring
  rwa [q] at h

lemma move_col (j : ℕ) : HasSum (fun i => move b d i j) 0 := by
  have h : HasSum (fun i => move b d i j) (∑ i ∈ Finset.range 5, move b d i j) :=
    hasSum_sum_of_ne_finset_zero (fun _ hi => move_left _ _ (not_lt.mp
      (mt Finset.mem_range.mpr hi)) _)
  have q : (∑ i ∈ Finset.range 5, move b d i j) = 0 := by
    by_cases l : 4 < j
    · exact Finset.sum_eq_zero fun _ _ => move_right _ _ _ l
    push Not at l
    interval_cases j <;> norm_num [Finset.sum_range_succ,move] <;> ring
  rwa [q] at h

lemma move_diag (n : ℕ) : diag (move b d) n = 0 := by
  by_cases l : 8 < n
  · apply Finset.sum_eq_zero
    intro i hi
    by_cases k : 4 < i
    · exact move_left _ _ k _
    exact move_right _ _ _ (by omega)
  push Not at l
  interval_cases n <;> norm_num [diag,Finset.sum_range_succ,move] <;> ring

end Lower
end FinitePoissonSplitting
