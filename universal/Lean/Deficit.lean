module

public import JointCost
public import Widths

@[expose] public section

/-! # Tail cost for a retained site and a failed test at one level -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

def deficit (d : ℕ) (R : ℝ) (k l : ℕ) : Set (State d) :=
  awake d (rate d k) ∩ gapAt 0 (100*R) (width R l) (rate d (k-l))

variable [NeZero d]

theorem deficits (P : Poisson volume r μ) (hr : 0 < r) :
    ∃ H : ℝ, 0 < H ∧ ∀ (k l : ℕ) (R : ℝ), l ≤ k → 400*d ≤ width R l →
      0 < R → (factor d)^k ≤ R^d →
      (law μ).real (deficit d R k l) ≤
        H * (factor d)^k / (R^d)^2 * (2^l)⁻¹ := by
  have := law_prob P
  obtain ⟨t,ht⟩ := net_exists d
  obtain ⟨c,hc,b⟩ := joint_exp P hr
  have hB : 2 ≤ (2:ℝ)^d := le_self_pow₀ (by norm_num) (NeZero.ne d)
  obtain ⟨H,hH,g⟩ := exp_gain (T := (t.card:ℝ)) (by positivity) hc hB
  refine ⟨H,hH,fun k l R h ha hR hv => ?_⟩
  have u := cover_cost (D := awake d (rate d k)) (ρ := law μ) (q := rate d (k-l))
    ht (width_pos l hR) (fun y => b y _ _ _ ha (rate_pos d k).le
      (rate_anti d (Nat.sub_le k l)) (rate_le d _)) l 0
  rw [width_prod] at u
  apply le_trans u
  have hf : 0 < factor d := by unfold factor; positivity
  have eq : -c * rate d (k-l) * width R l ^ d =
      -(c*(R^d / (factor d)^k)*(2^d)^l) := by
    rw [mul_assoc,width_gain d k l h]
    ring
  rw [eq,rate_eq,mul_left_comm]
  have ub := g (R^d / (factor d)^k) ((one_le_div (by positivity)).mpr hv) l
  refine (mul_le_mul_of_nonneg_left ub (inv_nonneg.mpr (pow_nonneg hf.le k))).trans_eq ?_
  field_simp

end UniversalPoisson.Levels
