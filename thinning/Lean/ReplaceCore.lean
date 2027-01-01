module

public import LateDisintegration

@[expose] public section

/-!
# Thinning the torus part while keeping every circle point
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]
open Family Counts TV CircleRows
namespace Density
variable (D : Density)

lemma g_type {g : X p ≃ᵐ X p} (h : g ∈ D.group p) (x : X p) :
    label (g x) = none ↔ label x = none := by
  obtain ⟨k,_,⟨z,rfl⟩,rfl⟩ := h
  exact shift_eq k (label x)

lemma mem_core (C : Cloud (X p)) (x) : x ∈ (D.core C).pts ↔ x ∈ C.pts ∧ label x = none :=
  (D.model p).mem_parts C none x

lemma core_valid (p : ℕ) [Fact p.Prime] : Thinning (D.group p) D.core := by
  refine ⟨D.core_meas p,fun C x h => ((D.mem_core _ _).mp h).1,?_⟩
  intro g h C
  ext x
  obtain ⟨x,rfl⟩ := g.surjective x
  simp [D.mem_core,Cloud.move,D.g_type h]

def replace (T : Cloud (X p) → Cloud (X p)) (C : Cloud (X p)) :=
  (D.model p).merge (changed none T ((D.model p).parts C))

lemma mem_replace (T : Cloud (X p) → Cloud (X p)) (C : Cloud (X p)) (x) :
    x ∈ (D.replace T C).pts ↔
      if label x = none then x ∈ (T (D.core C)).pts else x ∈ C.pts := by
  rw [replace,(D.model p).mem_merge]
  by_cases q : (D.model p).label x = none
  · rw [q,changed,ite_eq_left rfl,ite_eq_left (show label x = none from q)]
    rfl
  rw [changed,ite_eq_right q,ite_eq_right (show label x ≠ none from q),(D.model p).mem_parts]
  simp

lemma replace_valid {T : Cloud (X p) → Cloud (X p)} (h : Thinning (D.group p) T) :
    Thinning (D.group p) (D.replace T) := by
  let F := D.model p
  refine ⟨F.merge_meas.comp ((change_meas none h.meas).comp F.parts_meas),
    fun C => F.merge_sub (fun i => ?_),?_⟩
  · unfold changed
    split
    · exact h.sub _
    exact Finset.Subset.refl _
  · intro g hg C
    ext x
    obtain ⟨x,rfl⟩ := g.surjective x
    have e (C : Cloud (X p)) : g x ∈ (C.move g).pts ↔ x ∈ C.pts := by simp [Cloud.move]
    rw [e,D.mem_replace,D.mem_replace,(D.core_valid p).equiv _ hg,h.equiv _ hg]
    simp only [e,D.g_type hg]

def outside (C : Cloud (X p)) := D.replace (fun _ => ∅) C

lemma outside_valid (p : ℕ) [Fact p.Prime] : Thinning (D.group p) D.outside :=
  D.replace_valid Thinning.erase

lemma mem_outside (C : Cloud (X p)) (x) :
    x ∈ (D.outside C).pts ↔ x ∈ C.pts ∧ label x ≠ none := by
  rw [outside,D.mem_replace]
  by_cases e : label x = none <;> simp [e]

lemma partition_card (C : Cloud (X p)) :
    (D.core C).card + (D.outside C).card = C.card := by
  have e : (D.core C).pts ∪ (D.outside C).pts = C.pts := by
    ext x
    simp only [Finset.mem_union,D.mem_core,D.mem_outside]
    tauto
  have h : Disjoint (D.core C).pts (D.outside C).pts :=
    Finset.disjoint_left.mpr fun x p q => ((D.mem_outside C x).mp q).2 ((D.mem_core C x).mp p).2
  exact (Finset.card_union_of_disjoint h).symm.trans (congrArg Finset.card e)

lemma shape_move {g : X p ≃ᵐ X p} (h : g ∈ D.group p) :
    ∃ k, ∀ C : Cloud (X p), ∀ i, D.shape (C.move g) (shift k i) = D.shape C i := by
  obtain ⟨k,_,⟨z,rfl⟩,rfl⟩ := h
  let g := (translate z).trans (rot k)
  let F := D.model p
  refine ⟨k,fun C i => ?_⟩
  have e : F.parts (C.move g) (shift k i) = (F.parts C i).move g := by
    ext x
    obtain ⟨x,rfl⟩ := g.surjective x
    have t : F.label (g x) = shift k (F.label x) := rfl
    simp [F.mem_parts,t,Cloud.move]
  exact (congrArg Cloud.card e).trans (card_move _ _)

lemma E_stable {g : X p ≃ᵐ X p} (h : g ∈ D.group p) (C : Cloud (X p)) :
    C.move g ∈ D.E p ↔ C ∈ D.E p := by
  obtain ⟨k,e⟩ := D.shape_move h
  change D.shape (C.move g) = once ↔ D.shape C = once
  have a (i : L p) : once (shift k i) = once i := by cases i <;> rfl
  constructor
  · intro t
    exact funext fun i => by rw [← e C i,t,a]
  intro t
  funext i
  obtain ⟨j,rfl⟩ := (shift k).surjective i
  rw [e,t,a]

end Density
end EquivariantThinning.Tori.Late.Cycle
