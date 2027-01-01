module

public import TailWeights

@[expose] public section

/-!
# The mass available after each index

Every subsum below the weight at i excludes all indices up to i,
and is bounded by the remaining mass.
-/
open Set Filter
open scoped Topology Classical
noncomputable section
namespace EquivariantThinning
namespace Label
namespace Tail
variable {ε η : ℝ} (t : Tail ε η) {A B : Set ℕ} {i : ℕ}

lemma part_nonneg (A : Set ℕ) : 0 ≤ part t.w A :=
  tsum_nonneg fun i => Set.indicator_nonneg (fun k _ => (t.pos k).le) i

lemma part_le (s : A ⊆ B) : part t.w A ≤ part t.w B := by
  refine (t.total.summable.indicator A).tsum_le_tsum (fun n => ?_)
    (t.total.summable.indicator B)
  by_cases h : n ∈ A
  · simp [h,s h]
  · rw [Set.indicator_of_notMem h]
    exact Set.indicator_nonneg (fun k _ => (t.pos k).le) _

lemma le_part (h : i ∈ A) : t.w i ≤ part t.w A := by
  rw [← part_singleton t.w i]
  exact t.part_le (singleton_subset_iff.mpr h)

lemma part_insert (h : i ∉ A) : part t.w (insert i A) = t.w i + part t.w A := by
  have a : HasSum (({i} : Set ℕ).indicator t.w) (t.w i) := by
    have h' := (t.total.summable.indicator {i}).hasSum
    rwa [show ∑' n, ({i} : Set ℕ).indicator t.w n = t.w i from part_singleton t.w i] at h'
  refine HasSum.tsum_eq ((a.add (t.total.summable.indicator A).hasSum).congr_fun ?_)
  intro n
  by_cases e : n = i
  · subst n; simp [h]
  · simp [Set.indicator,e]

lemma part_after (i : ℕ) : part t.w (Ici i) = t.R i := by
  induction i with
  | zero => simp [part,t.total.tsum_eq,t.start,show Ici (0:ℕ) = univ by ext; simp]
  | succ i ih =>
    have e : insert i (Ici (i+1)) = Ici i := by
      ext n
      simp only [mem_insert_iff,mem_Ici]
      omega
    have a := t.part_insert (show i ∉ Ici (i+1) by simp)
    rw [e,ih,t.split i] at a
    exact (add_left_cancel a).symm

lemma gap_bound (h : part t.w A < t.w i) : part t.w A ≤ t.R (i+1) := by
  rw [← t.part_after]
  refine t.part_le (fun j hj => ?_)
  exact Nat.lt_of_not_ge (fun le => (t.antitone le).not_gt ((t.le_part hj).trans_lt h))

end Tail
end Label
end EquivariantThinning
