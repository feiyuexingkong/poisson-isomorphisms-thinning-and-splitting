module

public import Crowd
public import Tickets

@[expose] public section

/-! # Two specified remote trial locations -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

def outer (R : ℝ) (p : Space d) := 3*R ≤ dist p 0 ∧ dist p 0 ≤ 4*R

structure Zones (R : ℝ) (p q : Space d) : Prop where
  size : 100 ≤ R
  first : outer R p
  second : outer R q
  spaced : 100 ≤ dist p q

def pointCase (R : ℝ) (p q : Space d) (k : ℕ) : Set (State d) :=
  {w | ∃ a b c : ℕ, dist (pt w a) 0 < 1/2 ∧ dist (pt w b) p < 1/2 ∧
    dist (pt w c) q < 1/2 ∧ a ∈ active w (k+1) ∧
    w.2 b ∈ Ico (rate d (k+1)) (rate d k) ∧ w.2 c ∈ Ico (rate d (k+1)) (rate d k) ∧
    ∀ i, dist (pt w i) 0 ≤ 12*R → i ∈ active w k → i = a ∨ i = b ∨ i = c}

variable {p q : Space d}

theorem pointCase_meas (R : ℝ) (p q : Space d) (k : ℕ) : MeasurableSet (pointCase R p q k) := by
  have m (i : ℕ) (l : Space d) : Measurable fun w : State d => dist (pt w i) l :=
    (pt_meas.comp (measurable_id.prodMk measurable_const)).dist measurable_const
  have u (i : ℕ) : Measurable fun w : State d => w.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  unfold pointCase
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun a => ?_
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun b => ?_
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun c => ?_
  simp only [ofPred_and]
  refine (measurableSet_lt (m a 0) measurable_const).inter
    ((measurableSet_lt (m b p) measurable_const).inter
    ((measurableSet_lt (m c q) measurable_const).inter
    ((active_meas a _).inter (((u b) measurableSet_Ico).inter (((u c) measurableSet_Ico).inter ?_)))))
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurableSet_le (m i 0) measurable_const).imp
    ((active_meas i k).imp (MeasurableSet.const _))

theorem apart {x y : Space d} (l : 100 ≤ dist p q)
    (a : dist x p < 1/2) (b : dist y q < 1/2) : x ≠ y := by
  rintro rfl
  linarith [dist_triangle p x q, dist_comm p x]

theorem place (h : outer R p) (l : 100 ≤ R) {x : Space d} (a : dist x p < 1/2) :
    2*R+1 ≤ dist x 0 ∧ dist x 0 ≤ 5*R := by
  constructor <;> linarith [h.1,h.2,dist_triangle x p 0,dist_triangle p x 0,dist_comm x p]

end UniversalPoisson.Levels
