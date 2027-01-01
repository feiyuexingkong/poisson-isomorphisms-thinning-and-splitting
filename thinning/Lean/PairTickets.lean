module

public import BalancedRows
public import BandConservation

@[expose] public section

/-!
# An injective assignment of k distinct pairs and the same-circle pair at each label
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

variable {k : ℕ}

lemma same_len (i : I) : length (twins i i) = 2 := by
  simp [length,twins,duplicate,Finset.sum_add_distrib,rowOf]

lemma same_weight (a : ℝ) (i : I) : weight a (twins i i) = orbit m a 2 / 2 := by
  rw [weight,same_len,twins_denom]

omit [Fintype I] in
lemma same_not_flat (i : I) : ¬ flat (twins i i) := by
  intro h
  have q := h i
  rw [twins_left] at q
  contradiction

structure Tickets (I : Type*) [Fintype I] (k : ℕ) where
  pair : I → Fin k → Layer I 2
  mem : ∀ i t, i ∈ (pair i t).val
  inj : ∀ i t j u, pair i t = pair j u → i = j ∧ t = u

theorem make_tickets (hm : 2 ≤ m) (hk : 2*k < m) : Nonempty (Tickets I k) := by
  obtain ⟨g,c,b⟩ := subsets I (by decide : 0 < 2) hm
  have p (i : I) : k ≤ load g i := by
    have t := (range_bound b i).2
    rw [layer_card] at t
    have l := Nat.mul_le_mul_left m (show 2*k ≤ m-1 by omega)
    have e := Nat.two_mul_choose_two m
    by_contra! u
    have z := Nat.mul_le_mul_left m (show load g i + 1 ≤ k by omega)
    nlinarith only [l,e,t,z]
  let choose (i : I) (t : Fin k) : {s // g s = i} :=
    (Fintype.equivFin _).symm (Fin.castLE (p i) t)
  refine ⟨⟨fun i t => (choose i t).val,?_,?_⟩⟩
  · intro i t
    have q := c (choose i t).val
    rwa [(choose i t).property] at q
  · intro i t j u e
    have q := (choose i t).property
    rw [e,(choose j u).property] at q
    subst j
    exact ⟨rfl,Fin.castLE_injective (p i) ((Fintype.equivFin _).symm.injective
      (show choose i t = choose i u from Subtype.ext e))⟩

namespace Tickets

variable (T : Tickets I k)

abbrev Key (I : Type*) (k : ℕ) := I × Option (Fin k)

def row : Key I k → I → ℕ
  | (i,none) => twins i i
  | (i,some t) => rowOf (T.pair i t).val

lemma injective : Function.Injective T.row := by
  rintro ⟨i,_|t⟩ ⟨j,_|u⟩ h
  · have e := congrArg support h
    simp only [row,twins_support,Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
      Finset.singleton_inj] at e
    rw [e]
  · rw [row,row] at h
    exact (same_not_flat i (h.symm ▸ no_dup (T.pair j u).val)).elim
  · rw [row,row] at h
    exact (same_not_flat j (h ▸ no_dup (T.pair i t).val)).elim
  · obtain ⟨rfl,rfl⟩ := T.inj i t j u (Subtype.ext (rowOf_inj h))
    rfl

lemma row_length (x) : length (T.row x) = 2 := by
  rcases x with ⟨i,_|t⟩
  · exact same_len _
  · rw [row,rowOf_len,size]

lemma eligible (x : Key I k) : 0 < T.row x x.1 := by
  rcases x with ⟨i,_|t⟩
  · simp [row,twins_left]
  · simp [row,rowOf,T.mem]

end Tickets

end CircleRows
end Tori
end EquivariantThinning
