module

public import IIDCloud

@[expose] public section

/-!
# Pointwise descent from labelled rules to finite configurations

A rule on labelled tuples must be independent of the labelling on every
input. Equivariance and inclusion are also required on every input.
The measurable section used for descent may be unrelated to the action.
-/
open MeasureTheory Set
noncomputable section
namespace IIDCloud

variable {S : Type*} [MeasurableSpace S] {n : ℕ}
variable {G : Set (S ≃ᵐ S)} {T : Cloud S → Cloud S}

/-- The original pointwise definition of a thinning. -/
structure Thinning (G : Set (S ≃ᵐ S)) (T : Cloud S → Cloud S) : Prop where
  meas : Measurable T
  sub : ∀ a, T a ⊆ a
  equiv : ∀ g ∈ G, ∀ a, T (a.move g) = (T a).move g

abbrev LabelRule (S : Type*) (n : ℕ) := (Fin n → S) → Cloud S

structure Row (G : Set (S ≃ᵐ S)) (f : LabelRule S n) : Prop where
  meas : Measurable f
  sub : ∀ x, f x ⊆ sample x
  labels : ∀ π x, f (perm π x) = f x
  equiv : ∀ g ∈ G, ∀ x, f (g ∘ x) = (f x).move g

lemma Thinning.empty (h : Thinning G T) : T ∅ = ∅ :=
  eq_of_subset (h.sub _) (Nat.zero_le _)

lemma Row.keep [MeasurableEq S] :
    Row G (sample (n := n)) :=
  ⟨measurable_sample,fun _ => Finset.Subset.refl _,sample_perm,fun g _ => move_sample g⟩

lemma Row.erase : Row G (fun _ : Fin n → S => ∅) :=
  ⟨measurable_const,fun _ => empty_subset _,fun _ _ => rfl,fun g _ _ => (move_empty g).symm⟩

lemma Thinning.row [MeasurableEq S] (h : Thinning G T) :
    Row G (T ∘ sample (n := n)) where
  meas := h.meas.comp measurable_sample
  sub := fun _ => h.sub _
  labels := fun π x => congrArg T (sample_perm π x)
  equiv := fun g hg x => (congrArg T (move_sample g x)).trans (h.equiv g hg _)

lemma Thinning.identity : Thinning G id :=
  ⟨measurable_id,fun _ => Finset.Subset.refl _,fun _ _ _ => rfl⟩

lemma Thinning.erase : Thinning G (fun _ => ∅) :=
  ⟨measurable_const,fun _ => empty_subset _,fun g _ _ => (move_empty g).symm⟩

variable [StandardBorelSpace S]

def assemble (F : ∀ n, LabelRule S n) (a : Cloud S) :=
  F a.card (enum (⟨a,rfl⟩ : Class S a.card))

variable {F : ∀ n, LabelRule S n}

lemma assemble_class (F : ∀ n, LabelRule S n) (a : Class S n) :
    assemble F a = F n (enum a) := by
  rcases a with ⟨a,rfl⟩
  rfl

lemma assemble_sub (h : ∀ n, Row G (F n)) (a : Cloud S) : assemble F a ⊆ a := by
  have e := (h a.card).sub (enum (⟨a,rfl⟩ : Class S a.card))
  rwa [enum_sample] at e

lemma assemble_sample (h : ∀ n, Row G (F n)) (x : Fin n → S) :
    assemble F (sample x) = F n x := by
  classical
  by_cases hx : Function.Injective x
  · let a : Class S n := ⟨sample x,card_sample hx⟩
    obtain ⟨π,he⟩ := perm_of_sample_eq hx (enum_inj a) (enum_sample a).symm
    exact (assemble_class F a).trans ((congrArg (F n) he).trans ((h n).labels π x))
  · have k : sample x = ∅ := by simp [sample,hx]
    have empty : assemble F ∅ = ∅ := eq_of_subset (assemble_sub h _) (Nat.zero_le _)
    rw [k,empty]
    have b := (h n).sub x
    rw [k] at b
    exact (eq_of_subset b (Nat.zero_le _)).symm

theorem assemble_thinning (h : ∀ n, Row G (F n)) : Thinning G (assemble F) where
  meas := measurable_iff.mpr fun n => by
    rw [show assemble F ∘ sample (n := n) = F n from funext (assemble_sample h)]
    exact (h n).meas
  sub := assemble_sub h
  equiv := by
    intro g hg a
    suffices ∀ n (x : Fin n → S), assemble F ((sample x).move g) =
        (assemble F (sample x)).move g by
      have e := this _ (enum (⟨a,rfl⟩ : Class S a.card))
      rwa [enum_sample] at e
    intro n x
    rw [← move_sample,assemble_sample h,assemble_sample h]
    exact (h n).equiv g hg x

end IIDCloud
