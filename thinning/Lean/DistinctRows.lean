module

public import SupportShares
public import SubsetDemands

@[expose] public section

/-!
# Rows without repetitions are finite subsets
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

def flat (z : I → ℕ) := ∀ i, z i ≤ 1

def rowOf (s : Finset I) (i : I) : ℕ := if i ∈ s then 1 else 0

lemma support_rowOf (s : Finset I) : support (rowOf s) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [support_iff,rowOf,h]

lemma rowOf_support {z : I → ℕ} (h : flat z) : rowOf (support z) = z := by
  funext i
  have t := h i
  simp only [rowOf,support_iff]
  split <;> omega

omit [Fintype I] in
lemma no_dup (s : Finset I) : flat (rowOf s) := by
  intro i
  unfold rowOf
  split <;> decide

lemma rowOf_inj : Function.Injective (rowOf (I := I)) :=
  Function.LeftInverse.injective support_rowOf

lemma rowOf_len (s : Finset I) : length (rowOf s) = s.card := by
  simp [length,rowOf]

lemma rowOf_denom (s : Finset I) : denominator (rowOf s) = 1 := by
  apply Finset.prod_eq_one
  intro i _
  unfold rowOf
  split <;> simp

lemma rowOf_weight {j : ℕ} (s : Layer I j) :
    weight a (rowOf s.val) = orbit m a j := by
  rw [weight,rowOf_denom,rowOf_len,size s,div_one]

lemma rowOf_share {j : ℕ} (s : Layer I j) (i : I) :
    share (rowOf s.val) i = Rounding.split s i := by
  simp only [share,support_rowOf,size s,Rounding.split]

lemma flat_off {z : I → ℕ} (h : flat z) : z ∉ range reserved := by
  rintro ⟨y,rfl⟩
  exact absurd ((repeated y).trans (h _)) (by decide)

lemma rowOf_free {j : ℕ} (hj : 3 ≤ j) (s : Layer I j) :
    free a b (rowOf s.val) = orbit m a j := by
  rw [free,booked_zero b (flat_off (no_dup _)),sub_zero,large,
    ite_eq_left (by rw [rowOf_len,size s]; exact hj),rowOf_weight]

abbrev Level (I : Type*) [Fintype I] := Fin (Fintype.card I - 2)

abbrev Packed (I : Type*) [Fintype I] :=
  Σ t : Level I, Layer I (t.val+3)

def packedRow (p : Packed I) := rowOf p.2.val

lemma packed_len (p : Packed I) : length (packedRow p) = p.1.val + 3 := by
  rw [packedRow,rowOf_len,size]

lemma packed_inj : Function.Injective (packedRow (I := I)) := by
  rintro ⟨x,s⟩ ⟨y,t⟩ h
  have eq : x = y := by
    have e := congrArg length h
    rw [packed_len,packed_len] at e
    exact Fin.ext (Nat.add_right_cancel e)
  subst y
  exact congrArg (Sigma.mk x) (Subtype.ext (rowOf_inj h))

lemma packed_iff (z : I → ℕ) : z ∈ range packedRow ↔ 3 ≤ length z ∧ flat z := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨by rw [packed_len]; omega,no_dup _⟩
  · rintro ⟨h,p⟩
    have t := rowOf_len (support z)
    rw [rowOf_support p] at t
    have q := Finset.card_le_univ (support z)
    let x : Level I := ⟨length z - 3,by omega⟩
    exact ⟨⟨x,⟨support z,Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,by simp only [x]; omega⟩⟩⟩,rowOf_support p⟩

end CircleRows
end Tori
end EquivariantThinning
