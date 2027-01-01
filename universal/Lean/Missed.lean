module

public import Deficit

@[expose] public section

/-! # Summing the complete multiscale cost -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

def missed (d : ℕ) (K : ℕ) : Set (State d) :=
  awake d (rate d (K+1)) ∪
  ⋃ k ∈ Finset.range (K+1), ⋃ l ∈ Finset.range (k+1), deficit d (4^K) k l

variable [NeZero d]

theorem missed_cost (P : Poisson volume r μ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 400*d ≤ (2:ℝ)^K →
      (law μ).real (missed d K) ≤ C / ((4:ℝ)^K)^d := by
  have := law_prob P
  obtain ⟨H,hH,g⟩ := deficits P hr
  refine ⟨1 + 4*H,by positivity,fun K base => ?_⟩
  let V := ((4:ℝ)^K)^d
  have v : 0 < V := by unfold V; positivity
  have e : (factor d)^K = V := by unfold V factor; rw [← pow_mul,Nat.mul_comm,pow_mul]
  have f : 1 ≤ factor d := le_trans (by norm_num) (two_factor d)
  have a : 0 < factor d := by linarith
  have t := awake_bound P hr (rate_le d (K+1)) (rate_pos d _).le
  have z : rate d (K+1) ≤ 1 / V := by
    rw [rate_eq,inv_eq_one_div,← e]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ f (Nat.le_succ K))
  unfold missed
  rw [add_div]
  refine (measureReal_union_le _ _).trans (add_le_add (t.trans z) ?_)
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine le_trans (b := ∑ k ∈ Finset.range (K+1), (2*H/V^2)*(factor d)^k) ?_ ?_
  · refine Finset.sum_le_sum fun k hk => ?_
    have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine le_trans (b := ∑ l ∈ Finset.range (k+1),
      (H*(factor d)^k/V^2)*(2^l)⁻¹) ?_ ?_
    · refine Finset.sum_le_sum fun l hl => ?_
      have u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      exact g k l _ u (base.trans (width_large K l (u.trans h))) (by positivity)
        ((pow_le_pow_right₀ f h).trans_eq e)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (Radius.inverse_sum le_rfl _) (by positivity)).trans_eq ?_
    ring
  rw [← Finset.mul_sum]
  have p := Radius.power_sum (two_factor d) K
  rw [e] at p
  refine (mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ 2*H/V^2)).trans_eq ?_
  change 2*H/V^2*(2*V) = 4*H/V
  field_simp
  ring

end UniversalPoisson.Levels
