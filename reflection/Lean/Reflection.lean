module

public import Unmarked
public import HazardTail
public import PalmRealize

@[expose] public section

/-! # Reflection-equivariant finitary isomorphisms of stationary renewal processes -/

open MeasureTheory Set Filter Function
noncomputable section
namespace RenewalSymmetry

open Hazard Palm Palm.Config

/-- Two unmarked point processes on the line, with arbitrary positive
absolutely continuous gaps having exponential tails. -/
theorem renewal_isomorphism (F G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (p : ∀ᵐ x ∂F, 0 < x) (q : ∀ᵐ x ∂G, 0 < x)
    (f : F ≪ volume) (g : G ≪ volume) (u : ExpTail F) (v : ExpTail G) :
    Nonempty (Iso view view (stationaryRenewal F) (stationaryRenewal G)) := by
  have a : GapData F := ⟨inferInstance,p,f,u.moment p⟩
  have b : GapData G := ⟨inferInstance,q,g,v.moment q⟩
  obtain ⟨d⟩ := unmarked_bridge a b
  exact Config.realize d p q

/-- Spinka, Problem 12, with arbitrary positive target intensity. -/
theorem reflection_isomorphism (F : Measure ℝ) [IsProbabilityMeasure F]
    (p : ∀ᵐ x ∂F, 0 < x) (ac : F ≪ volume) (u : ExpTail F) {a : ℝ} (ha : 0 < a) :
    Nonempty (Iso view view (stationaryRenewal F) (stationaryRenewal (exponential a))) := by
  let := exponential_probability ha
  obtain ⟨d⟩ := unmarked_exponential p ac (u.moment p) ha
  exact Config.realize d p (exponential_positive ha)

end RenewalSymmetry
