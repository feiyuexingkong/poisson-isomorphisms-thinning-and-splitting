module

public import TwoZones

@[expose] public section

/-! # Three separated public trials are independent -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

variable [NeZero d] {p q : Space d}

omit [NeZero d] in
theorem tests_apart (a : 100 ≤ dist p q) : Disjoint (testBall p) (testBall q) := by
  apply disjoint_left.mpr
  intro v h b
  linarith [mem_ball.mp h,mem_ball.mp b,dist_triangle p v q,dist_comm p v]

theorem triad (P : Poisson volume r μ) (z : Zones R p q) :
    μ ((hit (0 : Space d) ∩ hit p) ∩ hit q) = μ (hit 0)^3 := by
  have a : Disjoint (testBall 0) (testBall p) :=
    tests_apart (by linarith [dist_comm p 0,z.first.1,z.size])
  have b : Disjoint (testBall 0) (testBall q) :=
    tests_apart (by linarith [dist_comm q 0,z.second.1,z.size])
  let A := testBall (0 : Space d) ∪ testBall p
  have l : cut A ⁻¹' (hit 0 ∩ hit p) = hit 0 ∩ hit p := by
    ext x
    exact and_congr (enlarged subset_union_left x) (enlarged subset_union_right x)
  have u := (P.indep (A := testBall 0) (B := testBall p) measurableSet_ball measurableSet_ball a).measure_inter_preimage_eq_mul
    _ _ (hit_meas 0) (hit_meas p)
  rw [hit_depends,hit_depends,hit_stationary P p] at u
  have k : Disjoint A (testBall q) := disjoint_union_left.mpr ⟨b,tests_apart z.spaced⟩
  have g := (P.indep (A := A) (B := testBall q) (measurableSet_ball.union measurableSet_ball) measurableSet_ball k
    ).measure_inter_preimage_eq_mul _ _ ((hit_meas 0).inter (hit_meas p)) (hit_meas q)
  rw [l,hit_depends,hit_stationary P q,u] at g
  rw [g,pow_succ,sq]

end UniversalPoisson.Levels
