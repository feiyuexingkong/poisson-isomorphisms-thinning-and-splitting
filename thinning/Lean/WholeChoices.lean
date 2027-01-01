module

public import DistinctRows

@[expose] public section

/-!
# Rounding all distinct-label rows and tracking the discrepancies
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace CircleRows
open Rounding Bands TV Counts

variable {I : Type*} [Fintype I] {a b : ℝ}
local notation "m" => Fintype.card I

structure Whole (I : Type*) [Fintype I] where
  pick : Packed I → I
  mem : ∀ p, pick p ∈ p.2.val
  balanced : ∀ t i j, load (fun s => pick ⟨t,s⟩) i ≤ load (fun s => pick ⟨t,s⟩) j + 1

lemma make_whole (I : Type*) [Fintype I] : Nonempty (Whole I) := by
  have h (t : Level I) := subsets I (j := t.val + 3) (by omega) (by have := t.isLt; omega)
  choose g v q using h
  exact ⟨⟨fun p => g p.1 p.2,fun p => v _ _,q⟩⟩

def oneAt (i j : I) : ℝ := if j = i then 1 else 0

omit [Fintype I] in
lemma oneAt_nonneg (i j : I) : 0 ≤ oneAt i j := by unfold oneAt; split <;> norm_num

lemma oneAt_sum (i : I) : ∑ j, oneAt i j = 1 := by simp [oneAt]

omit [Fintype I] in
lemma oneAt_load {X : Type*} [Fintype X] (g : X → I) (i : I) :
    ∑ x, oneAt (g x) i = load g i := by
  simp only [oneAt,eq_comm (a := i),Finset.sum_boole,load,Fintype.card_subtype]

namespace Whole
variable (w : Whole I)

def diff (a : ℝ) (i : I) (p : Packed I) :=
  orbit m a (p.1.val + 3) * (oneAt (w.pick p) i - share (packedRow p) i)

def discrepancy (a : ℝ) (i : I) := ∑ p, w.diff a i p

def delta (a : ℝ) (i : I) : (I → ℕ) → ℝ :=
  Function.extend packedRow (w.diff a i) 0

lemma delta_eq (p : Packed I) (i : I) :
    w.delta a i (packedRow p) = w.diff a i p := packed_inj.extend_apply _ _ _

lemma delta_zero {z : I → ℕ} (h : z ∉ range packedRow) (i : I) :
    w.delta a i z = 0 := Function.extend_apply' _ _ _ h

lemma delta_sum (a : ℝ) (i : I) : HasSum (w.delta a i) (w.discrepancy a i) :=
  (hasSum_extend_zero packed_inj).mpr (hasSum_fintype _)

lemma diff_sum (p : Packed I) : ∑ i, w.diff a i p = 0 := by
  simp only [diff,← Finset.mul_sum,Finset.sum_sub_distrib,oneAt_sum,
    share_sum (show 0 < length (packedRow p) by rw [packed_len]; omega),sub_self,mul_zero]

lemma discrepancy_sum (a : ℝ) : ∑ i, w.discrepancy a i = 0 := by
  unfold discrepancy
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun p _ => w.diff_sum p

lemma delta_row (a : ℝ) (z : I → ℕ) : ∑ i, w.delta a i z = 0 := by
  by_cases e : z ∈ range packedRow
  · obtain ⟨p,rfl⟩ := e
    simp only [w.delta_eq,w.diff_sum]
  exact Finset.sum_eq_zero fun i _ => w.delta_zero e i

lemma new_row (a b : ℝ) (p : Packed I) (i : I) :
    free a b (packedRow p) * share (packedRow p) i + w.delta a i (packedRow p) =
      free a b (packedRow p) * oneAt (w.pick p) i := by
  rw [w.delta_eq,diff,show free a b (packedRow p) = orbit m a (p.1.val + 3) from
    rowOf_free (by omega) p.2]
  ring

lemma level_sum (a : ℝ) (t : Level I) (i : I) :
    (∑ s, w.diff a i ⟨t,s⟩) = orbit m a (t.val+3) *
      ((load (fun s => w.pick ⟨t,s⟩) i : ℝ) - ∑ s : Layer I (t.val+3), Rounding.split s i) := by
  simp only [diff,packedRow,rowOf_share,← Finset.mul_sum,Finset.sum_sub_distrib,
    oneAt_load (fun s => w.pick ⟨t,s⟩)]

lemma gap (hm : 2 ≤ m) (ha : 0 < a) (i j : I) :
    w.discrepancy a i - w.discrepancy a j ≤ ∑ t : Level I, orbit m a (t.val+3) := by
  rw [discrepancy,discrepancy,Fintype.sum_sigma,Fintype.sum_sigma,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro t _
  rw [w.level_sum,w.level_sum,split_columns i j,← mul_sub]
  apply mul_le_of_le_one_right (orbit_pos hm ha _).le
  have q : (load (fun s => w.pick ⟨t,s⟩) i : ℝ) ≤ load (fun s => w.pick ⟨t,s⟩) j + 1 :=
    by exact_mod_cast w.balanced t i j
  linarith only [q]

end Whole

end CircleRows
end Tori
end EquivariantThinning
