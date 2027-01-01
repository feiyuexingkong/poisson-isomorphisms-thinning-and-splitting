module

public import Widths

@[expose] public section

/-! # Choosing a level with bounded expected local occupancy -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

theorem reciprocal (d k : ℕ) : rate d k = 1 / ((4:ℝ)^k)^d := by
  rw [rate_eq,factor,← pow_mul,← pow_mul,Nat.mul_comm d k,inv_eq_one_div]

theorem choose_sparse (d : ℕ) [NeZero d] (l : 100 ≤ R) :
    ∃ k : ℕ, (13*R)^d * rate d k ≤ 1/2 ∧ 1/(416*R)^d ≤ rate d (k+1) := by
  have h : 0 < R := by linarith
  obtain ⟨n,u,v⟩ := exists_nat_pow_near (by linarith : 1 ≤ 26*R) (by norm_num : (1:ℝ) < 4)
  refine ⟨n+1,?_,?_⟩
  · rw [reciprocal,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),
      one_mul,mul_comm]
    calc
      2*(13*R)^d ≤ 2^d * (13*R)^d := by
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (NeZero.ne d))
          (by positivity)
      _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [reciprocal]
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [pow_succ,pow_succ]
  linarith

theorem choose_grid (d : ℕ) [NeZero d] (l : (400:ℝ)*d ≤ R) :
    ∃ m : ℕ, (100:ℝ)*d*m ≤ R/2 ∧ R/(400*d) ≤ m := by
  have h : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let m := ⌊R/(200*d)⌋₊
  have a : (m:ℝ)*(200*d) ≤ R := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (show 0 ≤ R/(200*d) from div_nonneg (by linarith) (by positivity)))
  have b : R < ((m:ℝ)+1)*(200*d) := (div_lt_iff₀ (by positivity)).mp
    (Nat.lt_floor_add_one _)
  refine ⟨m,by linarith,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

end UniversalPoisson.Levels
