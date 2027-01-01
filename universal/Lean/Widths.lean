module

public import CoverExponent

@[expose] public section

/-! # Dyadic widths for all lower levels -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

/-- Mesh width at distance l below a surviving level. -/
def width (R : ℝ) (l : ℕ) := R / (2:ℝ)^l

def factor (d : ℕ) := (4:ℝ)^d

theorem rate_eq (d k : ℕ) : rate d k = ((factor d)^k)⁻¹ := by
  simp [rate,factor,one_div,inv_pow]

theorem width_down (R : ℝ) (l : ℕ) : width R (l+1) = width R l / 2 := by
  rw [width,width,pow_succ]
  field_simp

theorem width_le (l : ℕ) (h : 0 ≤ R) : width R l ≤ R :=
  div_le_self h (one_le_pow₀ (by norm_num))

theorem width_pos (l : ℕ) (h : 0 < R) : 0 < width R l := by unfold width; positivity

theorem width_prod (R : ℝ) (l : ℕ) : 100 * width R l * 2^l = 100 * R := by
  rw [mul_assoc,width,div_mul_cancel₀ _ (by positivity)]

theorem width_gain (d k l : ℕ) (h : l ≤ k) (R : ℝ) :
    rate d (k-l) * (width R l)^d = R^d / (factor d)^k * ((2:ℝ)^d)^l := by
  rw [rate_eq,width,div_pow,← pow_mul,Nat.mul_comm l d,pow_mul]
  have m : factor d = (2^d)^2 := by
    unfold factor
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  have p : (factor d)^k = (factor d)^(k-l) * ((2:ℝ)^d)^l * ((2:ℝ)^d)^l := by
    rw [mul_assoc,← sq,← pow_mul,Nat.mul_comm l 2,pow_mul,← m,← pow_add,Nat.sub_add_cancel h]
  rw [p]
  unfold factor
  field_simp

variable [NeZero d]

theorem two_factor (d : ℕ) [NeZero d] : 2 ≤ factor d :=
  le_trans (by norm_num : (2:ℝ) ≤ 4)
    (le_self_pow₀ (by norm_num) (NeZero.ne d))

theorem width_large (K l : ℕ) (h : l ≤ K) : (2:ℝ)^K ≤ width (4^K) l := by
  rw [width,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2:ℝ)^K * 2^K := by gcongr; norm_num
    _ = 4^K := by rw [← mul_pow]; norm_num

end UniversalPoisson.Levels
