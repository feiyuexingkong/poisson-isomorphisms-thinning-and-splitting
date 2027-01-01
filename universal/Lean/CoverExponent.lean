module

public import CoverCost
public import NetTail

@[expose] public section

/-! # A geometric majorant for arbitrary fixed branching in the nets -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

theorem exp_gain {T c B : ℝ} (hT : 0 ≤ T) (hc : 0 < c) (hB : 2 ≤ B) :
    ∃ H : ℝ, 0 < H ∧ ∀ u : ℝ, 1 ≤ u → ∀ l : ℕ,
      T^(l+1) * Real.exp (-(c*u*B^l)) ≤ H * (2^l)⁻¹ / u^2 := by
  obtain ⟨m,h⟩ := pow_unbounded_of_one_lt (2*T) (show 1 < B by linarith)
  let C := ((m+2).factorial : ℝ)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨(T+1)*C / c^(m+2),by positivity,fun u hu l => ?_⟩
  have u0 : 0 < u := by linarith
  have b0 : 1 ≤ B^l := one_le_pow₀ (by linarith)
  have b : 0 < B := by linarith
  let x := c*u*B^l
  have xm : c^m * (2*T)^l ≤ x^m := by
    calc
      _ ≤ c^m * (B^m)^l := by gcongr
      _ = (c*B^l)^m := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm m l]
      _ ≤ x^m := by
        dsimp [x]
        gcongr
        exact le_mul_of_one_le_right hc.le hu
  have xs : (c*u)^2 ≤ x^2 := pow_le_pow_left₀ (by positivity)
    (le_mul_of_one_le_right (by positivity) b0) _
  have h1 := mul_le_mul xm xs (by positivity) (by dsimp [x]; positivity)
  rw [← pow_add] at h1
  have h2 : x^(m+2) ≤ C * Real.exp x := by
    have p := Real.pow_div_factorial_le_exp x (by dsimp [x]; positivity) (m+2)
    rw [mul_comm]
    exact (div_le_iff₀ hC).mp p
  have h3 := mul_le_mul (h1.trans h2) (show T ≤ T+1 by linarith) hT
    (mul_nonneg hC.le (Real.exp_pos _).le)
  rw [mul_pow] at h3
  change T^(l+1) * Real.exp (-x) ≤ _
  rw [Real.exp_neg,pow_succ T,pow_add c]
  field_simp
  convert h3 using 1 <;> ring

end UniversalPoisson.Levels
