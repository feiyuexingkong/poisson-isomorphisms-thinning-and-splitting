module

public import RowWeights

@[expose] public section

/-!
# Splitting each row equally among its distinct labels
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

def share (z : I → ℕ) (i : I) : ℝ :=
  if i ∈ support z then 1 / (support z).card else 0

lemma support_iff (z : I → ℕ) (i : I) : i ∈ support z ↔ 0 < z i := by
  simp [support]

lemma share_nonneg (z : I → ℕ) (i) : 0 ≤ share z i := by
  unfold share
  split <;> positivity

lemma share_off {z : I → ℕ} {i : I} (e : z i = 0) : share z i = 0 := by
  simp [share,support_iff,e]

lemma share_le (z : I → ℕ) (i) : share z i ≤ 1 := by
  unfold share
  split
  · rename_i h
    have p : 1 ≤ (support z).card := Finset.card_pos.mpr ⟨i,h⟩
    exact div_le_self zero_le_one (by exact_mod_cast p)
  · exact zero_le_one

lemma share_sum {z : I → ℕ} (e : 0 < length z) : ∑ i, share z i = 1 := by
  have t : (support z).Nonempty := by
    by_contra h
    have u (i) : z i = 0 := Nat.eq_zero_of_not_pos fun p => h ⟨i,(support_iff _ _).mpr p⟩
    simp [length,u] at e
  simp only [share,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (Finset.card_pos.mpr t)).ne'

lemma reserved_share (y : Many I) (i) : share (reserved y) i = share y.val i := by
  simp only [share,preserved]

lemma reindex_length (e : I ≃ I) (z : I → ℕ) : length (z ∘ e) = length z :=
  Equiv.sum_comp e z

lemma reindex_weight (e : I ≃ I) (z : I → ℕ) :
    weight a (z ∘ e) = weight a z := by
  have t : denominator (z ∘ e) = denominator z :=
    Equiv.prod_comp e (fun i => ((z i).factorial : ℝ))
  rw [weight,weight,t,reindex_length]

lemma reindex_share (e : I ≃ I) (z : I → ℕ) (i : I) :
    share (z ∘ e) i = share z (e i) := by
  have t : (support (z ∘ e)).card = (support z).card := by
    rw [support,support,Finset.card_filter,Finset.card_filter]
    exact e.sum_comp fun j => if 0 < z j then 1 else 0
  simp only [share,t,support_iff,Function.comp_apply]

end CircleRows
end Tori
end EquivariantThinning
