module

public import RegularLevels

@[expose] public section

/-! # Borel nearest-site ownership with ties settled by height -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}

variable {w : State d} {k i j : ℕ} {z : Space d}

def key (w : State d) (z : Space d) (i : ℕ) : ℝ ×ₗ ℝ ×ₗ ℕ :=
  toLex (dist z (pt w i),toLex (w.2 i,i))

def Wins (k : ℕ) (w : State d) (z : Space d) (i : ℕ) : Prop :=
  i ∈ active w k ∧ ∀ j ∈ active w k, key w z i ≤ key w z j

theorem key_distance (h : key w z i ≤ key w z j) : dist z (pt w i) ≤ dist z (pt w j) := by
  rcases Prod.Lex.le_iff.mp h with a|⟨a,_⟩
  · exact le_of_lt a
  · exact le_of_eq a

theorem winner_unique (h : Wins k w z i) (a : Wins k w z j) : i = j :=
  congrArg (fun p : ℝ ×ₗ ℝ ×ₗ ℕ => (ofLex (ofLex p).2).2)
    (le_antisymm (h.2 j a.1) (a.2 i h.1))

theorem Regular.winner (h : Regular w) (k : ℕ) (z : Space d) : ∃ i, Wins k w z i := by
  obtain ⟨a,ha⟩ := h.exists_site k
  let S := (pt w ⁻¹' closedBall z (dist z (pt w a))) ∩ active w k
  have f : S.Finite := (h.limited isBounded_closedBall).inter_of_left _
  have m : a ∈ S := ⟨mem_closedBall.mpr (dist_comm _ _).le,ha⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image f.toFinset (key w z)
    ⟨a,f.mem_toFinset.mpr m⟩
  refine ⟨i,(f.mem_toFinset.mp hi).2,fun j hj => ?_⟩
  by_cases b : dist z (pt w j) ≤ dist z (pt w a)
  · exact hmin j (f.mem_toFinset.mpr ⟨mem_closedBall.mpr (by rwa [dist_comm]),hj⟩)
  exact le_trans (hmin a (f.mem_toFinset.mpr m)) (Prod.Lex.le_iff.mpr (Or.inl (not_le.mp b)))

theorem wins_meas (k i : ℕ) : MeasurableSet {p : State d × Space d | Wins k p.1 p.2 i} := by
  have pos (j : ℕ) : Measurable (fun p : State d × Space d => dist p.2 (pt p.1 j)) :=
    measurable_snd.dist (pt_meas.comp (measurable_fst.prodMk measurable_const))
  have ht (j : ℕ) : Measurable (fun p : State d × Space d => p.1.2 j) :=
    (measurable_pi_apply j).comp measurable_fst.snd
  unfold Wins
  rw [ofPred_and,ofPred_forall]
  refine ((active_meas i k).preimage measurable_fst).inter (MeasurableSet.iInter fun j => ?_)
  apply ((active_meas j k).preimage measurable_fst).imp
  simp only [key,Prod.Lex.le_iff,ofLex_toLex]
  exact (measurableSet_lt (pos i) (pos j)).union ((measurableSet_eq_fun (pos i) (pos j)).inter
    ((measurableSet_lt (ht i) (ht j)).union ((measurableSet_eq_fun (ht i) (ht j)).inter
      (MeasurableSet.const _))))

theorem choose_owner (d k : ℕ) :
    ∃ f : State d × Space d → ℕ, Measurable f ∧ ∀ p i, Wins k p.1 p.2 i → f p = i := by
  classical
  let R (i : ℕ) (p : State d × Space d) := Wins k p.1 p.2 i ∨ ¬ ∃ j, Wins k p.1 p.2 j
  have ex (p) : ∃ i, R i p := by
    by_cases h : ∃ j, Wins k p.1 p.2 j
    · exact ⟨_,Or.inl h.choose_spec⟩
    exact ⟨0,Or.inr h⟩
  have m (i) : MeasurableSet {p | R i p} := by
    unfold R
    have f : MeasurableSet {p : State d × Space d | ∃ j, Wins k p.1 p.2 j} := by
      rw [ofPred_exists]
      exact MeasurableSet.iUnion fun j => wins_meas _ j
    rw [ofPred_or]
    exact (wins_meas _ _).union f.compl
  refine ⟨fun p => Nat.find (ex p),Measurable.find (f := fun i _ => i)
    (fun _ => measurable_const) m ex,fun p i h => ?_⟩
  exact winner_unique ((Nat.find_spec (ex p)).resolve_right (fun a => a ⟨i,h⟩)) h

def owner (k : ℕ) (w : State d) (z : Space d) := (choose_owner d k).choose (w,z)

theorem owner_meas (k : ℕ) : Measurable (uncurry (owner (d := d) k)) :=
  (choose_owner d k).choose_spec.1

theorem owner_eq (h : Wins k w z i) : owner k w z = i :=
  (choose_owner d k).choose_spec.2 _ _ h

theorem Regular.owns (h : Regular w) (k : ℕ) (z : Space d) : Wins k w z (owner k w z) := by
  obtain ⟨i,hi⟩ := h.winner k z
  rwa [owner_eq hi]

end UniversalPoisson.Levels
