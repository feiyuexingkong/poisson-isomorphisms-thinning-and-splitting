module

public import RankedRows

@[expose] public section

/-!
# A canonical frame for fewer than p labels on a prime cycle
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]

abbrev L (p : ℕ) := Option (ZMod p)

def shift (h : ZMod p) : L p ≃ L p := (Equiv.addLeft h).optionCongr

omit [Fact p.Prime] in
@[simp] lemma shift_none (h : ZMod p) : shift h none = none := rfl

omit [Fact p.Prime] in
@[simp] lemma shift_some (h i : ZMod p) : shift h (some i) = some (h + i) := rfl

omit [Fact p.Prime] in
@[simp] lemma shift_zero (i : L p) : shift 0 i = i := by cases i <;> simp

omit [Fact p.Prime] in
lemma shift_add (g h : ZMod p) (i : L p) : shift (g + h) i = shift g (shift h i) := by
  cases i <;> simp [add_assoc]

omit [Fact p.Prime] in
lemma shift_eq (h : ZMod p) (i : L p) : shift h i = none ↔ i = none :=
  show shift h i = shift h none ↔ i = none from (shift h).injective.eq_iff

def circles (l : Fin n → L p) := (Finset.univ.filter fun i => l i ≠ none).card

def frame (l : Fin n → L p) := (∑ i, (l i).getD 0) * (circles l : ZMod p)⁻¹

omit [Fact p.Prime] in
lemma circles_perm (π : P n) (l : Fin n → L p) : circles (perm π l) = circles l := by
  simp only [circles,Finset.card_filter]
  exact Equiv.sum_comp π (fun i => if l i ≠ none then (1 : ℕ) else 0)

omit [Fact p.Prime] in
lemma frame_perm (π : P n) (l : Fin n → L p) : frame (perm π l) = frame l := by
  rw [frame,circles_perm,frame]
  exact congrArg (· * (circles l : ZMod p)⁻¹) (Equiv.sum_comp π (fun i => (l i).getD 0))

omit [Fact p.Prime] in
lemma circles_shift (h : ZMod p) (l : Fin n → L p) : circles (shift h ∘ l) = circles l := by
  simp [circles,shift_eq]

omit [Fact p.Prime] in
lemma positive {l : Fin n → L p} (hl : l ≠ fun _ => none) : 0 < circles l := by
  by_contra! h
  apply hl
  funext i
  by_contra e
  exact (not_lt.mpr h) (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩)

lemma frame_shift_of_lt (h : ZMod p) (l : Fin n → L p)
    (hl : l ≠ fun _ => none) (q : circles l < p) :
    frame (shift h ∘ l) = h + frame l := by
  have u := (ZMod.isUnit_iff_coprime _ _).mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (show ¬p ∣ circles l from fun d => q.not_ge (Nat.le_of_dvd (positive hl) d))).symm
  have z (i : Fin n) :
      ((shift h ∘ l) i).getD 0 = (if l i ≠ none then h else 0) + (l i).getD 0 := by
    rw [Function.comp_apply]
    cases l i <;> simp
  rw [frame,circles_shift,frame]
  simp only [z,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change ((circles l : ZMod p) * h + _) * _ = _
  rw [add_mul,mul_comm _ h,mul_assoc,ZMod.mul_inv_of_unit _ u,mul_one]

lemma frame_shift (hn : n < p) (h : ZMod p) (l : Fin n → L p) (hl : l ≠ fun _ => none) :
    frame (shift h ∘ l) = h + frame l :=
  frame_shift_of_lt h l hl (lt_of_le_of_lt (by
    unfold circles
    exact le_trans (Finset.card_filter_le _ _) (by simp)) hn)

end EquivariantThinning.Tori.Late.Cycle
