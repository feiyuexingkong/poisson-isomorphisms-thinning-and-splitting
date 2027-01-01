module

public import Threat

@[expose] public section

/-! # A deterministic packing bound for every regular public chart -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

theorem crowd (u : Regular w) (D : Finset ℕ) (l : 1 ≤ R)
    (f : ∀ i ∈ D, dist (pt w i) 0 ≤ 12*R) : (D.card:ℝ) ≤ (13*R)^d := by
  let b (i : ℕ) := ball (pt w i) 1
  have a : (D : Set ℕ).PairwiseDisjoint b := by
    intro i _ j _ n
    apply disjoint_left.mpr
    intro z e h
    linarith [u.far i j n,mem_ball.mp e,mem_ball.mp h,
      dist_triangle (pt w i) z (pt w j),dist_comm (pt w i) z]
  have k : ⋃ i ∈ D, b i ⊆ ball 0 (13*R) := by
    intro z hz
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hz
    exact mem_ball.mpr (by linarith [mem_ball.mp h,f i hi,dist_triangle z (pt w i) 0])
  have e := measureReal_mono (μ := volume) k measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset a (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at e
  simp only [b,Measure.addHaar_real_ball_center volume,Finset.sum_const,nsmul_eq_mul] at e
  have v : 0 < volume.real (ball (0 : Space d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  refine le_of_mul_le_mul_right (e.trans_eq ?_) v
  rw [measureReal_def,Measure.addHaar_ball_of_pos _ _ (by linarith),
    finrank_euclideanSpace,Fintype.card_fin,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by exact pow_nonneg (by linarith) d)]
  rfl

end UniversalPoisson.Levels
