module

public import Reflection
public import ForwardPoisson

@[expose] public section

/-! # Main theorem, with the target law specified by its generating functional -/

open MeasureTheory
noncomputable section
namespace RenewalSymmetry

open Hazard Palm Palm.Config Forward

/-- Spinka's Question 12. Both spaces consist of all locally finite simple
point sets. The two maps commute with the full isometry group almost surely
and have measurable coding windows against arbitrary exterior completions. -/
theorem spinka_question_12 (F : Measure ℝ) [IsProbabilityMeasure F]
    (positive : ∀ᵐ x ∂F, 0 < x) (density : F ≪ volume)
    (tail : ExpTail F) {a : ℝ} (rate : 0 < a) :
    ∃ P : Measure Config, HomogeneousPoisson a P ∧
      Nonempty (Iso view view (stationaryRenewal F) P) :=
  ⟨stationaryRenewal (exponential a),homogeneous rate,
    reflection_isomorphism F positive density tail rate⟩

end RenewalSymmetry
