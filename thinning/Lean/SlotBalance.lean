module

public import RoundingSlots
public import BandNotation

@[expose] public section

/-!
# A bijection from real and dummy requests to the available slots
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Rounding

variable {I X : Type*} [Fintype I] [Fintype X]

variable {p : X → I → ℝ} {u : ℝ} {k : ℕ}

lemma real_total (rows : ∀ x, ∑ i, p x i = 1) (cols : ∀ i, ∑ x, p x i = u) :
    (Fintype.card X : ℝ) = Fintype.card I * u := by
  have e : ∑ x, ∑ i, p x i = ∑ i, ∑ x, p x i := Finset.sum_comm
  simpa [rows,cols] using e

lemma slot_bijection (pos : ∀ x i, 0 ≤ p x i)
    (rows : ∀ x, ∑ i, p x i = 1) (cols : ∀ i, ∑ x, p x i = u)
    (hm : (0:ℝ) < Fintype.card I) (hu : 0 < u) (hk : k ≤ u) (hk' : u < k+1) :
    ∃ (d : ℕ) (f : X ⊕ Fin d → I × Option (Fin k)), Bijective f ∧
      ∀ x, 0 < place p u k d x (f x) := by
  have n := real_total rows cols
  have le : Fintype.card X ≤ Fintype.card I * (k+1) := by
    have q := n.trans_le (mul_le_mul_of_nonneg_left hk'.le hm.le)
    exact_mod_cast q
  let d := Fintype.card I * (k+1) - Fintype.card X
  have e : (d:ℝ) = Fintype.card I * (k + 1 - u : ℝ) := by
    rw [show d = _ from rfl,Nat.cast_sub le,Nat.cast_mul,Nat.cast_add,Nat.cast_one,n,mul_sub]
  obtain ⟨f,t,v⟩ := representatives (place p u k d)
    (place_nonneg pos hu hk) (place_row rows hm) (fun i => (place_col cols hm hu e i).le)
  refine ⟨d,f,(Fintype.bijective_iff_injective_and_card f).mpr ⟨t,?_⟩,v⟩
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
  exact Nat.add_sub_of_le le

end EquivariantThinning.Tori.Rounding
