module

public import LowerTable

@[expose] public section

/-!
# A finite adjustment preserving rows, columns and antidiagonals

The parameters specify the changes at selected cells. The remaining
entries are a linear completion, with zero outside the six-by-six square.
-/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Mid

def patch (c23 c25 c33 c34 c35 c43 c53 c54 c21 s d : ℝ) : Table
  | 0,1 => -s
  | 0,2 => s
  | 1,0 => s
  | 1,1 => -d
  | 1,2 => -c21+d
  | 1,3 => -c23-c33-c43-c53
  | 1,4 => c23+c25+c33+c35+c43+c53-c54+c21-s
  | 1,5 => -c25-c35+c54
  | 2,0 => -s+d
  | 2,1 => c21
  | 2,2 => c33+c34+c43-d
  | 2,3 => c23
  | 2,4 => -c23-c25-c33-c34-c43-c21+s
  | 2,5 => c25
  | 3,0 => -d
  | 3,1 => c23-c34+c53+d
  | 3,2 => -c23-c33-c35-c53
  | 3,3 => c33
  | 3,4 => c34
  | 3,5 => c35
  | 4,1 => -c23-c25-c43+c54-c21+s
  | 4,2 => c23+c25+c35+c53+c21-s
  | 4,3 => c43
  | 4,4 => -c35-c53
  | 4,5 => -c54
  | 5,1 => c25+c34+c43-c53-c54
  | 5,2 => -c25-c34-c43
  | 5,3 => c53
  | 5,4 => c54
  | _,_ => 0

variable (c23 c25 c33 c34 c35 c43 c53 c54 c21 s d : ℝ)

lemma patch_highL {i : ℕ} (hi : 5 < i) (j : ℕ) :
    patch c23 c25 c33 c34 c35 c43 c53 c54 c21 s d i j = 0 := by
  unfold patch
  split <;> first | rfl | omega

lemma patch_highR (i : ℕ) {j : ℕ} (hj : 5 < j) :
    patch c23 c25 c33 c34 c35 c43 c53 c54 c21 s d i j = 0 := by
  unfold patch
  split <;> first | rfl | omega

lemma patch_row (i : ℕ) : HasSum (patch c23 c25 c33 c34 c35 c43 c53 c54 c21 s d i) 0 := by
  let M := patch c23 c25 c33 c34 c35 c43 c53 c54 c21 s d
  have h : HasSum (M i) (∑ j ∈ Finset.range 6, M i j) :=
    hasSum_sum_of_ne_finset_zero (fun _ hj =>
      patch_highR _ _ _ _ _ _ _ _ _ _ _ _ (not_lt.mp (mt Finset.mem_range.mpr hj)))
  have q : (∑ j ∈ Finset.range 6, M i j) = 0 := by
    by_cases l : 5 < i
    · exact Finset.sum_eq_zero fun _ _ => patch_highL _ _ _ _ _ _ _ _ _ _ _ l _
    push Not at l
    interval_cases i <;> norm_num [Finset.sum_range_succ,M,patch] <;> ring
  rwa [q] at h

lemma patch_col (j : ℕ) : HasSum (fun i => patch c23 c25 c33 c34 c35 c43 c53 c54 c21 s d i j) 0 := by
  let M := patch c23 c25 c33 c34 c35 c43 c53 c54 c21 s d
  have h : HasSum (fun i => M i j) (∑ i ∈ Finset.range 6, M i j) :=
    hasSum_sum_of_ne_finset_zero (fun _ hi =>
      patch_highL _ _ _ _ _ _ _ _ _ _ _ (not_lt.mp (mt Finset.mem_range.mpr hi)) _)
  have q : (∑ i ∈ Finset.range 6, M i j) = 0 := by
    by_cases l : 5 < j
    · exact Finset.sum_eq_zero fun _ _ => patch_highR _ _ _ _ _ _ _ _ _ _ _ _ l
    push Not at l
    interval_cases j <;> norm_num [Finset.sum_range_succ,M,patch] <;> ring
  rwa [q] at h

set_option maxHeartbeats 700000 in
lemma patch_diag (n : ℕ) : diag (patch c23 c25 c33 c34 c35 c43 c53 c54 c21 s d) n = 0 := by
  by_cases l : 10 < n
  · apply Finset.sum_eq_zero
    intro i hi
    by_cases k : 5 < i
    · exact patch_highL _ _ _ _ _ _ _ _ _ _ _ k _
    exact patch_highR _ _ _ _ _ _ _ _ _ _ _ _ (by omega)
  push Not at l
  interval_cases n <;> norm_num [diag,Finset.sum_range_succ,patch] <;> ring

end Mid
end FinitePoissonSplitting
