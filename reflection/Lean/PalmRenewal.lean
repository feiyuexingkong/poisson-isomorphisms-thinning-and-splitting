module

public import PalmTypical
public import Mathlib.Probability.ProductMeasure

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Line

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (F : Measure A)

/-- Independent, identically distributed intervals in *both* directions. -/
abbrev iid := Measure.infinitePi (fun _ : ℤ => F)

/-- Stationary version. F can refer to intervals with or without marks. -/
def renewal (len : A → ℝ) : Measure (State A) := suspend (iid F) (roof len)

variable [IsProbabilityMeasure F]

lemma iid_reindex (e : Equiv.Perm ℤ) :
    MeasurePreserving (fun x : Series A => x ∘ e) (iid F) (iid F) := by
  have he : (fun x : Series A => x ∘ e) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℤ => A) e.symm) := by
    funext x i
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    rw [Function.comp_apply,e.apply_symm_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rw [he]
  exact ⟨MeasurableEquiv.measurable _,Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => F) e.symm⟩

lemma iid_invariant : Invariant (iid F) :=
  fun n => iid_reindex F (Equiv.addLeft n)

lemma iid_eval (i : ℤ) : MeasurePreserving (fun x : Series A => x i) (iid F) F :=
  measurePreserving_eval_infinitePi _ _

lemma iid_map {G : Measure B} {f : A → B} (hf : MeasurePreserving f F G) :
    MeasurePreserving (fun x : Series A => f ∘ x) (iid F) (iid G) := by
  refine ⟨Measurable.of_eval (fun i => hf.measurable.comp (measurable_pi_apply i)),?_⟩
  show (iid F).map (fun x i => f (x i)) = _
  rw [iid, Measure.infinitePi_map_pi _ (f := fun _ => f) (fun _ => hf.measurable)]
  simp only [hf.map_eq,iid]

variable {F} {len : A → ℝ}

lemma iid_roof (hp : ∀ᵐ a ∂F, 0 < len a) : ∀ᵐ x ∂iid F, 0 < roof len x :=
  (iid_eval F 0).quasiMeasurePreserving.ae hp

lemma iid_mean (F : Measure A) [IsProbabilityMeasure F] (hl : Measurable len) :
    mean (iid F) (roof len) = mean F len :=
  (iid_eval F 0).lintegral_comp hl.ennreal_ofReal

theorem renewal_probability (hl : Measurable len) (hp : ∀ᵐ a ∂F, 0 < len a) (ht : mean F len ≠ ∞) :
    IsProbabilityMeasure (renewal F len) :=
  suspend_probability _ (roof_meas hl) (mean_ne_zero (roof_meas hl) (iid_roof hp))
    (by rw [iid_mean F hl]; exact ht)

theorem renewal_stationary (hl : Measurable len) (hp : ∀ᵐ a ∂F, 0 < len a) :
    (system hl).Stationary (renewal F len) :=
  stationary hl (iid_invariant F) (iid_roof hp)

theorem renewal_valid (hl : Measurable len) (hp : ∀ᵐ a ∂F, 0 < len a) :
    ∀ᵐ p ∂renewal F len, Valid len p :=
  valid_ae hl (iid_invariant F) (iid_roof hp)

theorem renewal_equivariant (hl : Measurable len) (hp : ∀ᵐ a ∂F, 0 < len a) :
    (system hl).Equivariant (renewal F len) := equivariant hl (renewal_valid hl hp)

theorem renewal_palm (hl : Measurable len) (hp : ∀ᵐ a ∂F, 0 < len a) (ht : mean F len ≠ ∞) :
    (system hl).intensity (renewal F len) = (mean F len)⁻¹ ∧
      MeasurePreserving rootState (iid F) ((system hl).typical (renewal F len)) := by
  refine ⟨?_,root_mp hl (iid_invariant F) (iid_roof hp) (by rw [iid_mean F hl]; exact ht)⟩
  rw [renewal,intensity_law hl (iid_invariant F) (iid_roof hp),iid_mean F hl]

end Line
end RenewalSymmetry.Palm
