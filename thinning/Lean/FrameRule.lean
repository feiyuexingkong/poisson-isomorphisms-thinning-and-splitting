module

public import TurningRule

@[expose] public section

/-!
# Gluing by the chosen cyclic label, including the unmarked central component
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]

def bin (l : Fin n → L p) := if l = fun _ => none then none else some (frame l)

omit [Fact p.Prime] in
lemma bin_eq (l : Fin n → L p) : bin l = none ↔ l = fun _ => none := by simp [bin]

omit [Fact p.Prime] in
lemma bin_perm (π : P n) (l : Fin n → L p) : bin (perm π l) = bin l := by
  have e : perm π l = (fun _ => none) ↔ l = fun _ => none := by
    constructor
    · intro h
      funext i
      simpa [perm] using congrFun h (π.symm i)
    · intro h
      rw [h]
      rfl
  simp only [bin,frame_perm,e]

lemma bin_shift (hn : n < p) (h : ZMod p) (l : Fin n → L p) :
    bin (shift h ∘ l) = shift h (bin l) := by
  have e : (shift h ∘ l) = (fun _ => none) ↔ l = fun _ => none := by
    simp only [funext_iff,Function.comp_apply,shift_eq]
  by_cases t : l = fun _ => none
  · rw [bin,bin,ite_eq_left (e.mpr t),ite_eq_left t,shift_none]
  rw [bin,bin,ite_eq_right (mt e.mp t),ite_eq_right t,frame_shift hn h _ t,shift_some]

def binSet (i : L p) := {l : Fin n → L p | bin l = i}

omit [Fact p.Prime] in
lemma bin_symmetric (i : L p) : Symmetric (binSet (n := n) i) :=
  fun π l => by simp [binSet,bin_perm]

def binRow (F : Family (L p) S) (i) := (F.labels (n := n)) ⁻¹' (binSet i)

variable {F : Family (L p) S} {T U : LabelRule S n}

lemma bin_unique : UniqueCell (binRow (n := n) F) :=
  fun _ _ _ x y => Eq.trans (Eq.symm x) y

lemma bin_meas (i) : MeasurableSet (binRow (n := n) F i) := pattern_meas _ _

namespace Action
variable (R : Action F) [StandardBorelSpace S]

def branch (T U : LabelRule S n) : L p → LabelRule S n
  | none => U
  | some h => R.turn h T

def combine (T U : LabelRule S n) := patch (binRow F) (R.branch T U) ∅

omit [StandardBorelSpace S] in
lemma combine_eq (T U : LabelRule S n) (x : Fin n → S) :
    R.combine T U x = R.branch T U (bin (F.labels x)) x :=
  patch_on bin_unique _ _ (show x ∈ binRow F (bin (F.labels x)) from rfl)

lemma branch_rule (t : Row F.G T) (u : Row R.group U) (i) : Row F.G (R.branch T U i) := by
  cases i with
  | none => exact ⟨u.meas,u.sub,u.labels,fun g hg => u.equiv g (R.trans_mem hg)⟩
  | some h => exact R.turn_rule h t

theorem combine_rule (hn : n < p) (t : Row F.G T) (u : Row R.group U) :
    Row R.group (R.combine T U) := by
  have m := R.branch_rule t u
  have z : Row F.G (R.combine T U) := by
    refine ⟨patch_meas bin_unique bin_meas (fun i => (m i).meas) _,?_,?_,?_⟩
    · intro x
      rw [combine_eq]
      exact (m _).sub x
    · intro π x
      rw [combine_eq,combine_eq,show F.labels (perm π x) = perm π (F.labels x) from rfl,bin_perm]
      exact (m _).labels _ _
    · intro g hg x
      rw [combine_eq,combine_eq,show F.labels (g ∘ x) = F.labels x from funext fun i => F.stable g hg _]
      exact (m _).equiv _ hg _
  have v (h : ZMod p) (x : Fin n → S) :
      R.combine T U (R.rot h ∘ x) = (R.combine T U x).move (R.rot h) := by
    rw [combine_eq,combine_eq,R.labels_rot,bin_shift hn]
    cases bin (F.labels x) with
    | none => exact u.equiv _ (R.shift_mem h) _
    | some k => exact R.turn_shift k h T x
  refine ⟨z.meas,z.sub,z.labels,?_⟩
  rintro _ ⟨h,g,hg,rfl⟩ x
  rw [show (g.trans (R.rot h)) ∘ x = R.rot h ∘ (g ∘ x) from rfl,v,z.equiv _ hg,move_trans]

end Action

end EquivariantThinning.Tori.Late.Cycle
