module

public import Main
public import PalmExact

@[expose] public section

/-! # Isometry equivariance on every input, including exceptional configurations -/
open MeasureTheory
noncomputable section
namespace RenewalSymmetry

open Hazard Palm Palm.Config Forward

theorem renewal_exact (F G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (p : ∀ᵐ x ∂F, 0 < x) (q : ∀ᵐ x ∂G, 0 < x)
    (f : F ≪ volume) (g : G ≪ volume) (u : ExpTail F) (v : ExpTail G) :
    ∃ i : Iso view view (stationaryRenewal F) (stationaryRenewal G), i.Exact := by
  have a : GapData F := ⟨inferInstance,p,f,u.moment p⟩
  have b : GapData G := ⟨inferInstance,q,g,v.moment q⟩
  obtain ⟨d⟩ := unmarked_bridge a b
  exact Config.realize_exact d p q

/-- Equivariance holds pointwise. Invertibility and finiteness of the
coding radii are almost sure assertions in the two respective laws. -/
theorem spinka_exact (F : Measure ℝ) [IsProbabilityMeasure F]
    (positive : ∀ᵐ x ∂F, 0 < x) (density : F ≪ volume)
    (tail : ExpTail F) {a : ℝ} (rate : 0 < a) :
    ∃ P : Measure Config, HomogeneousPoisson a P ∧
      ∃ i : Iso view view (stationaryRenewal F) P, i.Exact := by
  let := exponential_probability rate
  obtain ⟨d⟩ := unmarked_exponential positive density (tail.moment positive) rate
  exact ⟨_,homogeneous rate,Config.realize_exact d positive (exponential_positive rate)⟩

end RenewalSymmetry
