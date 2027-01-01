module

public import DeletedSlots

@[expose] public section

/-!
# A pointwise thinning for each schedule below the input count
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

namespace Source

variable {F} {m : ℕ} (R : F.Source m)

variable [MeasurableEq S] {b : Counts.Seq} {w : ℝ}

lemma slab_labels (κ : P (m+1)) (x) (i) :
    perm κ x ∈ R.slab b w i ↔ x ∈ R.slab b w i := by
  simp only [slab,mem_ofPred_eq,R.V_label]

lemma slab_stable (i) : Cube.Stable F.G (R.slab b w i) := by
  intro g hg x
  simp only [slab,mem_ofPred_eq,R.V_stable g hg]

theorem deliver_row (s : Schedule (m+1) b w) : Row F.G (R.deliver b w) := by
  refine ⟨patch_meas (R.simple s) R.slab_meas R.keepN_meas _,?_,?_,?_⟩
  · intro x
    by_cases h : ∃ i, x ∈ R.slab b w i
    · obtain ⟨i,p⟩ := h
      rw [deliver,patch_on (R.simple s) _ _ p]
      obtain ⟨d,k⟩ := R.valid_kept (R.slab_pos s p)
      exact Finset.Subset.trans (sample_take (Nat.le_of_lt_succ i.isLt) d) k
    · rw [deliver,patch_off _ _ h]
      exact empty_subset _
  · intro κ x
    by_cases h : ∃ i, x ∈ R.slab b w i
    · obtain ⟨i,p⟩ := h
      have q := (R.slab_labels κ x i).mpr p
      rw [deliver,patch_on (R.simple s) _ _ p,patch_on (R.simple s) _ _ q]
      simp only [keepN,R.Y_label]
    · have k : ¬∃ i, perm κ x ∈ R.slab b w i :=
        fun ⟨i,p⟩ => h ⟨i,(R.slab_labels κ x i).mp p⟩
      rw [deliver,patch_off _ _ h,patch_off _ _ k]
  · intro g hg x
    change R.deliver b w (move g x) = _
    by_cases h : ∃ i, x ∈ R.slab b w i
    · obtain ⟨i,p⟩ := h
      have q := (R.slab_stable i g hg x).mpr p
      rw [deliver,patch_on (R.simple s) _ _ p,patch_on (R.simple s) _ _ q,
        keepN,R.Y_stable g hg (R.slab_pos s p)]
      exact move_sample _ _
    · have k : ¬∃ i, move g x ∈ R.slab b w i :=
        fun ⟨i,p⟩ => h ⟨i,(R.slab_stable i g hg x).mp p⟩
      rw [deliver,patch_off _ _ h,patch_off _ _ k,move_empty]

end Source

theorem Arcs.smaller [MeasurableEq S] {F : Family I S} (a : F.Arcs) (r : F.TripleRule)
    {m : ℕ} (h : 2 ≤ m) {b : Counts.Seq} {w : ℝ} (s : Schedule (m+1) b w) :
    ∃ f : LabelRule S (m+1), Row F.G f ∧ Delivers F.law w b f := by
  obtain ⟨R⟩ := a.source r h
  exact ⟨_,R.deliver_row s,R.deliver_law s⟩

end Family
end Tori
end EquivariantThinning
