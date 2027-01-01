module

public import DeletedOrder

@[expose] public section

/-!
# Pointwise symmetries of the ordered survivors
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

namespace Source

variable {F} {m : ℕ} (R : F.Source m)

variable [MeasurableEq S] {x : Fin (m+1) → S}

lemma relabel (κ : P (m+1)) (x : Fin (m+1) → S) :
    R.decision (perm κ x) = R.decision x := by
  by_cases p : ∃ r, perm κ x ∈ R.event r
  · obtain ⟨⟨σ,l,π⟩,q⟩ := p
    have t : x ∈ R.event (σ,l,κ * π) := q
    rw [R.on_event q,R.on_event t]
    rfl
  · have u : ¬∃ r, x ∈ R.event r := by
      rintro ⟨⟨σ,l,π⟩,q⟩
      refine p ⟨(σ,l,κ⁻¹ * π),?_⟩
      change perm (κ⁻¹ * π) (perm κ x) ∈ R.region l σ 1
      rw [perm_perm,mul_inv_cancel_left]
      exact q
    rw [decision,patch_off _ _ p,patch_off _ _ u]

omit [MeasurableEq S] in
lemma event_stable (r : Index I m) : Cube.Stable F.G (R.event r) :=
  fun g hg x => R.region_stable _ _ _ g hg (perm r.2.2 x)

lemma V_stable : Invariant F.G R.V := by
  intro g hg x
  by_cases p : ∃ r, x ∈ R.event r
  · obtain ⟨r,q⟩ := p
    rw [V,V,R.on_event q,R.on_event ((R.event_stable r g hg x).mpr q)]
    exact R.residual_stable _ _ g hg _
  · have u : ¬∃ r, move g x ∈ R.event r := by
      rintro ⟨r,q⟩
      exact p ⟨r,(R.event_stable r g hg x).mp q⟩
    rw [R.off_event u,R.off_event p]

omit [MeasurableEq S] in
lemma event_of_pos (h : 0 < R.V x) : ∃ r, x ∈ R.event r := by
  by_contra e
  exact h.ne' (R.off_event e)

lemma Y_stable (g) (hg : g ∈ F.G) (h : 0 < R.V x) :
    R.Y (move g x) = move g (R.Y x) := by
  obtain ⟨r,q⟩ := R.event_of_pos h
  rw [Y,Y,R.on_event q,R.on_event ((R.event_stable r g hg x).mpr q)]
  rfl

lemma Y_kept (h : 0 < R.V x) :
    Function.Injective x ∧ ∃ ρ : P (m+1), R.Y x = kept ρ x := by
  obtain ⟨⟨σ,l,π⟩,q⟩ := R.event_of_pos h
  have e : Function.Injective (perm π x) := q.2.2.1
  refine ⟨?_,π * σ,?_⟩
  · simpa only [perm,Function.comp_def,Equiv.apply_symm_apply] using e.comp π.symm.injective
  · rw [Y,R.on_event q]
    rfl

end Source

end Family
end Tori
end EquivariantThinning
