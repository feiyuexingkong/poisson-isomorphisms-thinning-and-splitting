module

public import PairTickets

@[expose] public section

/-!
# Admissible row allocations for the singleton mass coming from pairs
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

variable {k : ℕ} {x : ℝ}

structure Charge (a b : ℝ) (z : I → ℕ) (f : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ f i
  member : ∀ i, z i = 0 → f i = 0
  integral : flat z → unsplit a z f
  bound : booked b z + ∑ i, f i ≤ weight a z

lemma Low.booked_le (h : Low m a b) (z : I → ℕ) : booked b z ≤ weight a z := by
  by_cases e : z ∈ range reserved
  · obtain ⟨y,rfl⟩ := e
    exact (h.booked_lt y).le
  rw [booked_zero _ e]
  exact weight_nonneg h.pos.le _

lemma Low.no_charge (h : Low m a b) (z : I → ℕ) : Charge a b z 0 :=
  ⟨fun _ => le_rfl,fun _ _ => rfl,fun _ => Or.inl fun _ => rfl,by simpa using h.booked_le z⟩

namespace Tickets
variable (T : Tickets I k)

def pay (a x : ℝ) (y : Key I k) : ℝ :=
  if y.2 = none then x / m else orbit m a 2

def pairsOnly (a x : ℝ) (z : I → ℕ) (i : I) :=
  Function.extend T.row (fun y => pay a x y * oneAt y.1 i) 0 z

lemma pairsOnly_on (a x : ℝ) (y) (i) :
    T.pairsOnly a x (T.row y) i = pay a x y * oneAt y.1 i :=
  T.injective.extend_apply _ _ _

lemma pairsOnly_off (a x : ℝ) {z} (e : z ∉ range T.row) :
    T.pairsOnly a x z = 0 :=
  funext fun _ => Function.extend_apply' _ _ _ e

lemma pairsOnly_other (a x : ℝ) {z} (e : length z ≠ 2) : T.pairsOnly a x z = 0 :=
  T.pairsOnly_off a x (by rintro ⟨y,rfl⟩; exact e (T.row_length y))

lemma valid (h : Low m a b) (hx : x ∈ Icc 0 (samePairs m a)) (z) :
    Charge a b z (T.pairsOnly a x z) := by
  by_cases e : z ∈ range T.row
  · obtain ⟨y,rfl⟩ := e
    have p : 0 ≤ pay a x y := by
      unfold pay
      split
      · exact div_nonneg hx.1 (card_pos h.card).le
      · exact (orbit_pos h.card h.pos _).le
    refine ⟨fun i => by rw [T.pairsOnly_on]; exact mul_nonneg p (oneAt_nonneg _ _),?_,?_,?_⟩
    · intro i t
      have l : i ≠ y.1 := by rintro rfl; exact (T.eligible y).ne' t
      rw [T.pairsOnly_on,oneAt,ite_eq_right l,mul_zero]
    · intro t
      rcases y with ⟨i,_|j⟩
      · exact (same_not_flat i t).elim
      right
      refine ⟨i,by simp [row,rowOf,T.mem],fun q => ?_⟩
      rw [T.pairsOnly_on,row,rowOf_weight (T.pair i j)]
      simp [pay]
    · rw [booked_small _ (by rw [T.row_length]; decide : length (T.row y) < 3),zero_add]
      simp only [T.pairsOnly_on,← Finset.mul_sum,oneAt_sum,mul_one]
      rcases y with ⟨i,_|j⟩
      · rw [row,same_weight,pay,ite_eq_left rfl,div_le_iff₀ (card_pos h.card)]
        exact hx.2.trans_eq (by rw [samePairs]; ring)
      · rw [row,rowOf_weight (T.pair i j)]
        simp [pay]
  rw [T.pairsOnly_off a x e]
  exact h.no_charge _

lemma columns (hm : 2 ≤ m) (a x : ℝ) (i : I) :
    HasSum (fun z => T.pairsOnly a x z i) ((mixed m a k + x) / m) := by
  apply (hasSum_extend_zero T.injective (f := fun y => pay a x y * oneAt y.1 i)).mpr
  have p := card_pos hm
  convert hasSum_fintype (fun y : Key I k => pay a x y * oneAt y.1 i) using 1
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option,pay,ite_true,reduceCtorEq,ite_false]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,
    oneAt,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [mixed]
  field_simp
  ring

end Tickets

end CircleRows
end Tori
end EquivariantThinning
