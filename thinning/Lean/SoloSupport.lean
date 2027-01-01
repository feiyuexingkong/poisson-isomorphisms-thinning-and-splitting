module

public import SupportAnchors
public import BandNotation

@[expose] public section

/-!
# A quadratic supply of triple supports for every single occupied label
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Rounding

variable {I X : Type*} [Fintype I] [Fintype X]

local notation "m" => Fintype.card I

lemma triple_count (M : ℕ) (h : 1 ≤ M) :
    M * (M-1).choose 2 = M.choose 3 * 3 := by
  have e := Nat.add_one_mul_choose_eq (M-1) 2
  rwa [Nat.sub_add_cancel h] at e

namespace Anchor
variable (R : Anchor I)

def incident (i : I) := Finset.univ.filter (fun s : Layer I 3 => i ∈ s.val)
def available (i : I) := (incident i).filter (fun s => R.index s.val ≠ i)
def used (i : I) := load (fun s : Layer I 3 => R.index s.val) i

lemma counts (i : I) : (R.available i).card + R.used i = (m-1).choose 2 := by
  have v : (incident i).card = (m-1).choose 2 := by
    simpa [incident,Finset.singleton_subset_iff] using
      upper_card ({i} : Finset I) (by simp : ({i} : Finset I).card ≤ 3)
  have k : (incident i).filter (fun s => R.index s.val = i) =
      Finset.univ.filter (fun s : Layer I 3 => R.index s.val = i) := by
    ext s
    simp only [incident,Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_iff_right_of_imp fun e => e ▸ R.member _ (Finset.card_pos.mp (by rw [size]; decide))
  have b := Finset.card_filter_add_card_filter_not (s := incident i) (fun s => R.index s.val = i)
  rw [k,v,add_comm] at b
  rw [used,load,Fintype.card_subtype]
  exact b

lemma load_bound (i : I) : 3 * R.used i ≤ (m-1).choose 2 + 3 := by
  have p : 0 < m := Fintype.card_pos_iff.mpr ⟨i⟩
  have e := (range_bound R.balanced i).1
  rw [layer_card] at e
  change m * R.used i < (m).choose 3 + m at e
  apply le_of_mul_le_mul_left _ p
  rw [Nat.mul_add,triple_count _ p]
  linarith only [e]

lemma supply (i : I) (h : 48 ≤ m) : 4 * (m:ℝ)^2 ≤ 15 * (R.available i).card := by
  have t : (48:ℝ) ≤ m := by exact_mod_cast h
  have e : 2 * (((m-1).choose 2):ℝ) = (m-1:ℝ) * (m-2:ℝ) := by
    rw [Bands.pairs (by omega : 2 ≤ m-1),Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
    ring
  have w : 2 * (((m-1).choose 2):ℝ) ≤ 3 * (R.available i).card + 3 := by
    exact_mod_cast (show 2 * (m-1).choose 2 ≤ 3 * (R.available i).card + 3 by
      have := R.counts i
      have := R.load_bound i
      omega)
  nlinarith only [t,e,w]

lemma choose (i : I) {d : ℕ} (h : d ≤ (R.available i).card) :
    ∃ f : Fin d → Finset I, Injective f ∧ ∀ t,
      (f t).card = 3 ∧ i ∈ f t ∧ R.index (f t) ≠ i := by
  have u : d ≤ Fintype.card ↥(R.available i) := by rwa [Fintype.card_coe]
  let f (t : Fin d) := (Fintype.equivFin ↥(R.available i)).symm (Fin.castLE u t)
  refine ⟨fun t => (f t).val.val,fun s t e => Fin.castLE_injective u
    ((Fintype.equivFin _).symm.injective (show f s = f t from Subtype.ext (Subtype.ext e))),?_⟩
  intro t
  obtain ⟨x,y⟩ := Finset.mem_filter.mp (f t).property
  exact ⟨size _,(Finset.mem_filter.mp x).2,y⟩

end Anchor

end EquivariantThinning.Tori.Rounding
