module

public import EscapingActions
public import RootedDecision

@[expose] public section

/-!
# Equivariant thinnings in the presence of escaping automorphisms

The thinning need not have Poisson output. Its decisions are almost
surely all affirmative or almost surely all negative.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace
open scoped ENNReal Topology

noncomputable section
namespace PoissonGroups
namespace Config

variable {S : Type*} [TopologicalSpace S] [Group S] [IsTopologicalGroup S]
  [MeasurableSpace S] [BorelSpace S] [T2Space S] [SecondCountableTopology S]
  [StandardBorelSpace S] [SigmaCompactSpace S] [WeaklyLocallyCompactSpace S]
  {η : Measure S} [η.IsHaarMeasure] [η.IsMulRightInvariant] [NullSingletonClass η]
  {μ : Measure (Config S)} {a : ℝ} {F : Config S → Config S}

theorem Poisson.collapse (hm : Poisson η a μ) (ha : 0 < a)
    (mf : Measurable F) (sub : ∀ᵐ X ∂μ, (F X).pts ⊆ X.pts)
    (tr : ∀ t, Commutes (t * ·) F μ)
    (e : ℕ → S ≃ₜ* S) (esc : Escapes η (fun n => (e n).toHomeomorph))
    (mp : ∀ n, MeasurePreserving (e n) η η) (he : ∀ n, Commutes (e n) F μ) :
    (∀ᵐ X ∂μ, F X = X) ∨ (∀ᵐ X ∂μ, (F X).pts = ∅) := by
  obtain ⟨H,mh,eq⟩ := hm.at_origin ha mf tr
  have inv (n) := hm.invariant_decision ha eq (mp n) (he n)
  rcases hm.zero_one esc mp mh inv with yes|no
  · left
    have keep : ∀ᵐ p ∂η.prod μ, decideAt F p ↔ True := by
      filter_upwards [eq,Measure.quasiMeasurePreserving_snd.ae yes] with p hp h
      exact iff_true_intro (hp.mpr h)
    filter_upwards [sub,hm.transfer_decision ha mf sub keep] with X hx hk
    exact Config.ext (Subset.antisymm hx (fun z hz => (hk z hz).mpr trivial))
  right
  have drop : ∀ᵐ p ∂η.prod μ, decideAt F p ↔ False := by
    filter_upwards [eq,Measure.quasiMeasurePreserving_snd.ae no] with p hp h
    exact iff_false_intro (fun d => h (hp.mp d))
  filter_upwards [sub,hm.transfer_decision ha mf sub drop] with X hx hd
  exact eq_empty_iff_forall_notMem.mpr (fun z hz => (hd z (hx hz)).mp hz)

end Config
end PoissonGroups
