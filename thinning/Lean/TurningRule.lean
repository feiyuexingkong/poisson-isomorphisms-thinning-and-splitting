module

public import CyclicAction

@[expose] public section

/-!
# Conjugating a translation-equivariant rule by a cyclic shift
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]

namespace Action
variable {F : Family (L p) S} (R : Action F) {T : LabelRule S n}

def turn (h : ZMod p) (t : LabelRule S n) (x : Fin n → S) :=
  (t (R.rot (-h) ∘ x)).move (R.rot h)

lemma turn_on (h : ZMod p) (t : LabelRule S n) (x : Fin n → S) :
    R.turn h t (R.rot h ∘ x) = (t x).move (R.rot h) := by
  rw [turn,show R.rot (-h) ∘ (R.rot h ∘ x) = x from funext fun _ => R.rot_neg _ _]

lemma turn_shift (h k : ZMod p) (t : LabelRule S n) (x : Fin n → S) :
    R.turn (k+h) t (R.rot k ∘ x) = (R.turn h t x).move (R.rot k) := by
  have e : R.rot (-(k+h)) ∘ (R.rot k ∘ x) = R.rot (-h) ∘ x := by
    funext i
    simp only [Function.comp_apply,← R.add,neg_add_rev,add_assoc,neg_add_cancel,add_zero]
  have a : R.rot (k+h) = (R.rot h).trans (R.rot k) := by ext; exact R.add _ _ _
  rw [turn,e,turn,move_trans,a]

theorem turn_rule [StandardBorelSpace S] (h : ZMod p) (u : Row F.G T) :
    Row F.G (R.turn h T) := by
  refine ⟨(move_measurable _).comp (u.meas.comp (R.rot_sample (-h) n).measurable),?_,?_,?_⟩
  · intro x
    have e := move_sub (R.rot h) (u.sub (R.rot (-h) ∘ x))
    rwa [← move_sample,show R.rot h ∘ (R.rot (-h) ∘ x) = x from funext fun _ => R.neg_rot _ _] at e
  · intro π x
    rw [turn,show R.rot (-h) ∘ perm π x = perm π (R.rot (-h) ∘ x) from rfl,u.labels]
    rfl
  · intro g hg x
    obtain ⟨t,ht,a⟩ := R.conjugate (-h) g hg
    have e : t.trans (R.rot h) = (R.rot h).trans g := by
      ext y
      change R.rot h (t y) = g (R.rot h y)
      have b := a (R.rot h y)
      rw [R.rot_neg] at b
      rw [← b,R.neg_rot]
    rw [turn,show R.rot (-h) ∘ (g ∘ x) = t ∘ (R.rot (-h) ∘ x) from funext fun _ => a _,
      u.equiv _ ht,move_trans,e,turn,move_trans]

end Action

end EquivariantThinning.Tori.Late.Cycle
