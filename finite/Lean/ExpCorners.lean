module

public import MinimumEquations

@[expose] public section

/-! # Rational exponential bounds for a narrow bracket of the minimum -/
open Real Set
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum

lemma left_exp : 17035742154986/10000000000000 ≤ exp ((10654570473000/10000000000000)/2) ∧
    exp ((10654570473000/10000000000000)/2) ≤ 17035742154991/10000000000000 := by
  have h := abs_le.mp (exp_bound (x := (10654570473000/10000000000000)/2) (by norm_num) (show 0 < 16 by norm_num))
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  constructor <;> linarith

lemma left_lo : 21322432569676/10000000000000 ≤ exp ((15143491956197/10000000000000)/2) := by
  have h := (abs_le.mp (exp_bound (x := (15143491956197/10000000000000)/2) (by norm_num) (show 0 < 16 by norm_num))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

lemma left_hi : exp ((15143491956213/10000000000000)/2) ≤ 21322432569698/10000000000000 := by
  have h := (abs_le.mp (exp_bound (x := (15143491956213/10000000000000)/2) (by norm_num) (show 0 < 16 by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

lemma right_exp : 17035742156690/10000000000000 ≤ exp ((10654570475000/10000000000000)/2) ∧
    exp ((10654570475000/10000000000000)/2) ≤ 17035742156695/10000000000000 := by
  have h := abs_le.mp (exp_bound (x := (10654570475000/10000000000000)/2) (by norm_num) (show 0 < 16 by norm_num))
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  constructor <;> linarith

lemma right_lo : 21322432568796/10000000000000 ≤ exp ((15143491955372/10000000000000)/2) := by
  have h := (abs_le.mp (exp_bound (x := (15143491955372/10000000000000)/2) (by norm_num) (show 0 < 16 by norm_num))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

lemma right_hi : exp ((15143491955388/10000000000000)/2) ≤ 21322432568818/10000000000000 := by
  have h := (abs_le.mp (exp_bound (x := (15143491955388/10000000000000)/2) (by norm_num) (show 0 < 16 by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

lemma box_lo : 2132243/1000000 ≤ exp ((1514349195/1000000000)/2) := by
  have h := (abs_le.mp (exp_bound (x := (1514349195/1000000000)/2) (by norm_num) (show 0 < 16 by norm_num))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

lemma box_hi : exp ((1514349196/1000000000)/2) ≤ 2132244/1000000 := by
  have h := (abs_le.mp (exp_bound (x := (1514349196/1000000000)/2) (by norm_num) (show 0 < 16 by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

end Minimum
end FinitePoissonSplitting
