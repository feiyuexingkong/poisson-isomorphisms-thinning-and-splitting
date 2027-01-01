module

public import ExchangeCost

@[expose] public section

/-! # Geometry forcing a remote split under a visible parent -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

def threat (d : ℕ) (R : ℝ) : Set (State d) :=
  {w | ∃ k i j h : ℕ, dist (pt w i) 0 < 1/2 ∧ i ∈ active w (k+1) ∧
    j ∈ active w k ∧ h ∈ active w k ∧ j ≠ h ∧ parent w k j = i ∧ parent w k h = i ∧
    2*R + 1 ≤ dist (pt w j) 0 ∧ 2*R + 1 ≤ dist (pt w h) 0}

theorem threat_meas (d : ℕ) (R : ℝ) : MeasurableSet (threat d R) := by
  unfold threat
  have m (i : ℕ) : Measurable fun w : State d => dist (pt w i) 0 :=
    (pt_meas.comp (measurable_id.prodMk measurable_const)).dist measurable_const
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun k => ?_
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun j => ?_
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun h => ?_
  simp only [ofPred_and]
  exact (measurableSet_lt (m i) measurable_const).inter ((active_meas i _).inter
    ((active_meas j _).inter ((active_meas h _).inter ((MeasurableSet.const _).inter
      ((measurableSet_eq_fun (parent_meas k j) measurable_const).inter
        ((measurableSet_eq_fun (parent_meas k h) measurable_const).inter
          ((measurableSet_le measurable_const (m j)).inter
            (measurableSet_le measurable_const (m h)))))))))

open Local

theorem contest (u : Regular w) {h : ℕ} (m : j ∈ active w k) (n : h ∈ active w k)
    (ne : j ≠ h) (a : parent w k j = i) (b : parent w k h = i)
    (r : 2*R + 1 ≤ dist (pt w j) 0) (s : 2*R + 1 ≤ dist (pt w h) 0) :
    Contest R (region w (k+1) i) (region w k j) (pt w j) (pt w h) := by
  refine ⟨u.bounded _ _,?_,u.unit_region m,?_,?_⟩
  · intro z hz
    change parent w k (tag w z k) = i
    rw [show tag w z k = j from hz,a]
  · intro z hz
    have f : tag w z k = h := u.unit_region n hz
    refine ⟨?_,fun e => ne (Eq.trans (Eq.symm e) f)⟩
    change parent w k (tag w z k) = i
    rw [f,b]
  intro z hz
  rw [mem_closedBall] at hz
  rintro (t|t)
  · linarith [mem_ball.mp t,dist_triangle (pt w j) z 0,dist_comm z (pt w j)]
  linarith [mem_ball.mp t,dist_triangle (pt w h) z 0,dist_comm z (pt w h)]

end UniversalPoisson.Levels
