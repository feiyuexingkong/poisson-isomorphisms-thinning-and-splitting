module

public import ChamberSum

@[expose] public section

/-!
# Ordering an arbitrary fixed quota by integral scores
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late
open Cube EquivariantThinning.Ordering Repair

variable {I S : Type*} [Fintype I] [MeasurableSpace S] {n : ℕ}
variable (F : Family I S)

def cheapest (s : Rows n) (f : Fin n → ℕ) : Rows n := by
  let _ : Nonempty {r : Rows n // r.val.card = s.val.card} := ⟨s,rfl⟩
  exact (Finite.exists_min (fun r : {r : Rows n // r.val.card = s.val.card} =>
    ∑ i ∈ r.val.val, f i)).choose.val

lemma cheapest_size (s : Rows n) (f : Fin n → ℕ) : Repair.size (cheapest s f) = Repair.size s := by
  let _ : Nonempty {r : Rows n // r.val.card = s.val.card} := ⟨s,rfl⟩
  exact Fin.ext (Finite.exists_min (fun r : {r : Rows n // r.val.card = s.val.card} =>
    ∑ i ∈ r.val.val, f i)).choose.property

def Sorted (f : Fin n → ℕ) (b : Finset (Fin n)) : Prop :=
  ∀ i ∈ b, ∀ j ∉ b, f i ≤ f j

lemma cheapest_sorted (s : Rows n) (f : Fin n → ℕ) : Sorted f (cheapest s f).val := by
  intro i hi j hj
  let b := (cheapest s f).val
  have ci : i ∈ b := hi
  have cj : j ∉ b.erase i := fun h => hj (Finset.mem_of_mem_erase h)
  let r := insert j (b.erase i)
  have t : r.card = s.val.card := by
    have t : b.card = s.val.card := congrArg Fin.val (cheapest_size s f)
    have u := Finset.card_pos.mpr (show b.Nonempty from ⟨i,ci⟩)
    rw [show r = _ from rfl,Finset.card_insert_of_notMem cj,Finset.card_erase_of_mem ci]
    omega
  have pr : r ≠ Finset.univ := by
    intro h
    have lt := (Repair.size s).isLt
    change s.val.card < n at lt
    rw [h,Finset.card_univ,Fintype.card_fin] at t
    omega
  let _ : Nonempty {r : Rows n // r.val.card = s.val.card} := ⟨s,rfl⟩
  have u : ∑ k ∈ b, f k ≤ ∑ k ∈ r, f k :=
    (Finite.exists_min (fun z : {r : Rows n // r.val.card = s.val.card} =>
      ∑ k ∈ z.val.val, f k)).choose_spec ⟨⟨r,pr⟩,t⟩
  rw [← Finset.sum_erase_add b f ci, show r = insert j (b.erase i) from rfl,
    Finset.sum_insert cj] at u
  omega

lemma sorted_equal {l : Fin n → I} {f : Fin n → ℕ} (e : ∀ i j, f i = f j → l i = l j)
    {b d : Finset (Fin n)} (h : Sorted f b) (g : Sorted f d)
    (q : b.card = d.card) (a : ∀ i, F.Active l i → i ∈ b) : b = d := by
  by_contra z
  obtain ⟨i,hi,si⟩ := Finset.not_subset.mp (show ¬ b ⊆ d from
    fun t => z (Finset.eq_of_subset_of_card_le t q.ge))
  obtain ⟨j,hj,sj⟩ := Finset.not_subset.mp (show ¬ d ⊆ b from
    fun t => z (Finset.eq_of_subset_of_card_le t q.le).symm)
  apply sj (a j _)
  have t := e i j (le_antisymm (h _ hi _ sj) (g _ hj _ si))
  refine ⟨i,fun h => sj (h ▸ hi),?_⟩
  rw [t]
  exact F.irrefl _

end EquivariantThinning.Tori.Late
