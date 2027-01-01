module

public import ChamberIntegral

@[expose] public section

/-!
# Returning from the ordered chamber to a permutation-independent selection
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late
open Cube EquivariantThinning.Ordering Repair

variable {I S : Type*} [Fintype I] [MeasurableSpace S] {n : ℕ}
variable (F : Family I S)

variable {F} {K : Kernel I n}

def chooseCell {F : Family I S} (f : (Fin n → I) → LabelRule S n) (x : Fin n → S) := f (F.labels x) x

def orderSets (F : Family I S) (π : P n) := perm π ⁻¹' chamber n F.sortEntry

def rollout (F : Family I S) (f : (Fin n → I) → LabelRule S n) :=
  patch (orderSets F) (fun π => chooseCell (F := F) f ∘ perm π) ∅

variable [StandardBorelSpace S] (a : F.Arcs)
variable {f : (Fin n → I) → LabelRule S n}
variable (r : ∀ l, ChamberChoice F l (Ordering.size n) (due K l) task (f l))

include r in
omit [StandardBorelSpace S] in
lemma choose_meas : Measurable (chooseCell (F := F) f) := by
  have h : UniqueCell (F.row (n := n)) := fun _ _ _ x y => Eq.trans (Eq.symm x) y
  have e : chooseCell (F := F) f = patch F.row f ∅ := funext fun x =>
    (patch_on h f ∅ (show x ∈ F.row (F.labels x) from rfl)).symm
  rw [e]
  exact patch_meas h F.row_meas (fun l => (r l).meas) _

include a in
lemma unique_sets : UniqueCell (orderSets (n := n) F) := (a.domain n).unique

include a r in
theorem rollout_rule : Row F.G (rollout F f) := by
  have u := unique_sets (n := n) a
  refine ⟨patch_meas u (fun π => (a.domain n).meas.preimage (meas_perm π))
    (fun π => (choose_meas r).comp (meas_perm π)) _,?_,?_,?_⟩
  · intro x
    by_cases t : ∃ π, x ∈ orderSets F π
    · obtain ⟨π,t⟩ := t
      rw [rollout,patch_on u _ _ t]
      have k := (r (F.labels (perm π x))).sub (perm π x) ⟨rfl,t⟩
      rwa [sample_perm] at k
    rw [rollout,patch_off _ _ t]
    exact empty_subset _
  · intro κ x
    by_cases t : ∃ π, perm κ x ∈ orderSets F π
    · obtain ⟨π,t⟩ := t
      have v : x ∈ orderSets F (κ * π) := t
      rw [rollout,patch_on u _ _ t,patch_on u _ _ v]
      rfl
    have v : ¬∃ π, x ∈ orderSets F π := by
      rintro ⟨π,p⟩
      refine t ⟨κ⁻¹ * π,show x ∈ orderSets F (κ * (κ⁻¹ * π)) from ?_⟩
      rwa [mul_inv_cancel_left]
    rw [rollout,patch_off _ _ t,patch_off _ _ v]
  · intro g hg x
    have e (π : P n) : g ∘ x ∈ orderSets F π ↔ x ∈ orderSets F π :=
      (a.domain n).stable _ hg _
    by_cases t : ∃ π, x ∈ orderSets F π
    · obtain ⟨π,t⟩ := t
      rw [rollout,patch_on u _ _ t,patch_on u _ _ ((e π).mpr t)]
      change f (F.labels (g ∘ perm π x)) (g ∘ perm π x) =
        (f (F.labels (perm π x)) (perm π x)).move g
      rw [show F.labels (g ∘ perm π x) = F.labels (perm π x) from
        funext fun i => F.stable g hg _]
      exact (r _).move _ hg _
    have v : ¬∃ π, g ∘ x ∈ orderSets F π := by simpa only [e] using t
    rw [rollout,patch_off _ _ t,patch_off _ _ v]
    exact (move_empty _).symm

include a in
lemma rollout_on {l : Fin n → I} {x : Fin n → S} (h : x ∈ F.cell l) :
    rollout F f x = f l x := by
  have e : x ∈ orderSets F 1 := h.2
  rw [rollout,patch_on (unique_sets a) _ _ e,Function.comp_apply,perm_one,chooseCell,
    show F.labels x = l from h.1]

end EquivariantThinning.Tori.Late
