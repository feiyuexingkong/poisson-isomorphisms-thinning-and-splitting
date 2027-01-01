module

public import TailMoves
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Moving the first two diagonals onto the first axis

The aggregate perturbation below is the sum of the three low-count moves
with sources (0,1), (0,2) and (1,1). It is supported on a small rectangle
disjoint from both tail perturbations.
-/

open Real FinitePoissonSplitting
noncomputable section
namespace PoissonGroups

def low (a b : ℝ) : Table
  | 0,1 => -b
  | 0,2 => -(b^2/2)
  | 0,3 => b+b^2/2
  | 1,0 => b
  | 1,1 => -(a*b)
  | 1,3 => a*b-b
  | 2,0 => b^2/2+a*b
  | 2,3 => -(b^2/2+a*b)
  | 3,0 => -(b+b^2/2)
  | 3,1 => b
  | 3,2 => b^2/2
  | 4,0 => -(a*b)
  | 4,1 => a*b
  | _,_ => 0

variable {a b : ℝ}

lemma low_left (a b : ℝ) {i : ℕ} (hi : 4 < i) (j : ℕ) : low a b i j = 0 := by
  unfold low
  split <;> first | rfl | omega

lemma low_right (a b : ℝ) (i : ℕ) {j : ℕ} (hj : 3 < j) : low a b i j = 0 := by
  unfold low
  split <;> first | rfl | omega

lemma low_row (a b : ℝ) (i : ℕ) : HasSum (low a b i) 0 := by
  have h : HasSum (low a b i) (∑ j ∈ Finset.range 4, low a b i j) :=
    hasSum_sum_of_ne_finset_zero (fun _ hj => low_right _ _ _ (not_lt.mp
      (mt Finset.mem_range.mpr hj)))
  have eq : (∑ j ∈ Finset.range 4, low a b i j) = 0 := by
    by_cases hi : 4 < i
    · exact Finset.sum_eq_zero fun _ _ => low_left _ _ hi _
    push Not at hi
    interval_cases i <;> norm_num [Finset.sum_range_succ,low] <;> ring
  rwa [eq] at h

lemma low_col (a b : ℝ) (j : ℕ) : HasSum (fun i => low a b i j) 0 := by
  have h : HasSum (fun i => low a b i j) (∑ i ∈ Finset.range 5, low a b i j) :=
    hasSum_sum_of_ne_finset_zero (fun _ hi => low_left _ _ (not_lt.mp
      (mt Finset.mem_range.mpr hi)) _)
  have eq : (∑ i ∈ Finset.range 5, low a b i j) = 0 := by
    by_cases hj : 3 < j
    · exact Finset.sum_eq_zero fun _ _ => low_right _ _ _ hj
    push Not at hj
    interval_cases j <;> norm_num [Finset.sum_range_succ,low] <;> ring
  rwa [eq] at h

lemma low_diag (a b : ℝ) (n : ℕ) : diag (low a b) n = 0 := by
  by_cases hn : 7 < n
  · apply Finset.sum_eq_zero
    intro i hi
    by_cases hi : 4 < i
    · exact low_left _ _ hi _
    exact low_right _ _ _ (by omega)
  push Not at hn
  interval_cases n <;> norm_num [diag, Finset.sum_range_succ,low]
  ring

lemma low_nonneg (ha : b ≤ a) (hb : 9 ≤ b) (i j : ℕ) :
    0 ≤ expTerm a i * expTerm b j + low a b i j := by
  have bp : 0 < b := by linarith
  have ap : 0 < a := bp.trans_le ha
  have c : 0 ≤ a*b-b := by nlinarith
  have d : b + b^2/2 ≤ a^3/6 := by
    have h1 : b^3 ≤ a^3 := by gcongr
    nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hb)]
  have e : a*b ≤ a^4/24 := by
    have h1 : a*b ≤ a^2 := by nlinarith
    have h2 : 24 ≤ a^2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h2)]
  have f : b^2/2+a*b ≤ (a^2/2)*(b^3/6) := by
    have h1 : b^3/6 ≥ 3 := by
      have q : (9:ℝ)^3 ≤ b^3 := by gcongr
      linarith
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h1)]
  unfold low
  split
  all_goals first
    | exact add_nonneg (mul_nonneg (expTerm_pos ap _).le (expTerm_pos bp _).le) (by positivity)
    | norm_num [expTerm,Nat.factorial]
  all_goals linarith

end PoissonGroups
