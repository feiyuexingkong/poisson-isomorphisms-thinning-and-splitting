module

public import TransferMass
public import EqualColumns

@[expose] public section

/-!
# All residual mass can be split evenly with no fractional decisions on simple rows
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

def unsplit (a : ℝ) (z : I → ℕ) (f : I → ℝ) : Prop :=
  (∀ i, f i = 0) ∨ ∃ j, z j = 1 ∧ ∀ i, f i = weight a z * oneAt j i

structure Balanced (a b : ℝ) (s : (I → ℕ) → I → ℝ) : Prop where
  positive : ∀ z i, 0 ≤ s z i
  eligible : ∀ z i, z i = 0 → s z i = 0
  whole : ∀ z, flat z → unsplit a z (s z)
  total : ∀ z, ∑ i, s z i = free a b z
  columns : ∀ i, HasSum (fun z => s z i) (Bands.residual a b / m)

namespace Whole
variable (w : Whole I)

def amount (a b : ℝ) (z : I → ℕ) (i : I) :=
  free a b z * share z i + w.delta a i z + w.net a i z

lemma amount_eq (a b : ℝ) (p : Packed I) (i : I) :
    w.amount a b (packedRow p) i = weight a (packedRow p) * oneAt (w.pick p) i := by
  rw [amount,w.new_row,w.net_flat a (z := packedRow p) (no_dup _),add_zero,packedRow,rowOf_free (by omega :
    3 ≤ p.1.val+3) p.2,rowOf_weight p.2]

lemma amount_total (a b : ℝ) (z : I → ℕ) : ∑ i, w.amount a b z i = free a b z := by
  simp only [amount,Finset.sum_add_distrib,← Finset.mul_sum,w.delta_row,w.net_zero,add_zero]
  by_cases h : 0 < length z
  · rw [share_sum h,mul_one]
  rw [free_small _ _ (by omega : length z < 3),zero_mul]

lemma amount_pick (p : Packed I) : packedRow p (w.pick p) = 1 := by
  simp [packedRow,rowOf,w.mem p]

theorem balance (h : Low m a b)
    (p : HasSum (large (I := I) 3 a) (tail (pois a) 3))
    (q : HasSum (large (I := I) 2 b) (tail (pois b) 2)) :
    Balanced a b (w.amount a b) := by
  refine ⟨?_,?_,?_,w.amount_total a b,?_⟩
  · intro z i
    by_cases e : z ∈ range packedRow
    · obtain ⟨r,rfl⟩ := e
      rw [w.amount_eq]
      exact mul_nonneg (weight_nonneg h.pos.le _) (oneAt_nonneg _ _)
    rw [amount,w.delta_zero e,add_zero]
    exact w.net_capacity h _ _
  · intro z i t
    by_cases e : z ∈ range packedRow
    · obtain ⟨r,rfl⟩ := e
      have u : i ≠ w.pick r := by rintro rfl; rw [w.amount_pick] at t; contradiction
      rw [w.amount_eq,oneAt,ite_eq_right u,mul_zero]
    rw [amount,w.net_off _ t,w.delta_zero e,share_off t,mul_zero,zero_add,zero_add]
  · intro z hz
    by_cases e : z ∈ range packedRow
    · obtain ⟨r,rfl⟩ := e
      exact Or.inr ⟨_,w.amount_pick r,w.amount_eq a b r⟩
    have t : length z < 3 := lt_of_not_ge fun l => e ((packed_iff z).mpr ⟨l,hz⟩)
    left
    intro i
    rw [amount,w.net_flat _ hz,w.delta_zero e,free_small _ _ t,zero_mul,zero_add,zero_add]
  · intro i
    have t := ((free_columns h p q i).add (w.delta_sum a i)).add (w.net_sum a i)
    rw [add_neg_cancel_right] at t
    exact t

end Whole

theorem balanced_rows (h : Low m a b)
    (p : HasSum (large (I := I) 3 a) (tail (pois a) 3))
    (q : HasSum (large (I := I) 2 b) (tail (pois b) 2)) :
    ∃ s : (I → ℕ) → I → ℝ, Balanced a b s := by
  obtain ⟨w⟩ := make_whole I
  exact ⟨_,w.balance h p q⟩

end CircleRows
end Tori
end EquivariantThinning
