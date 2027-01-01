module

public import MarkerBridge
public import CodeChain

@[expose] public section

/-! # Two-sided codes on stationary unmarked renewal suspensions -/

open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry

open Hazard Palm Palm.Line

variable {F G : Measure ℝ} {a : ℝ}

/-- The law at each end is unmarked. No uniform source is supplied to the code. -/
theorem unmarked_bridge (f : GapData F) (g : GapData G) :
    Nonempty (Bridge (view id id) (view id id) (renewal F id) (renewal G id)) := by
  let := f.probability
  let := g.probability
  obtain ⟨x⟩ := Marker.mark F f.ac f.support f.finite_mean
  obtain ⟨y⟩ := Marker.mark G g.ac g.support g.finite_mean
  obtain ⟨z⟩ := Arrows.marked_isomorphism f g
  exact ⟨(x.trans z).trans y.symm⟩

theorem unmarked_exponential [IsProbabilityMeasure F]
    (hp : ∀ᵐ x ∂F, 0 < x) (hac : F ≪ volume) (hm : HasExpMoment F) (ha : 0 < a) :
    Nonempty (Bridge (view id id) (view id id)
      (renewal F id) (renewal (exponential a) id)) := by
  have f : GapData F := ⟨inferInstance,hp,hac,hm⟩
  have g := exponential_data ha
  let := g.probability
  obtain ⟨x⟩ := Marker.mark F hac hp f.finite_mean
  obtain ⟨y⟩ := Marker.mark (exponential a) g.ac g.support g.finite_mean
  obtain ⟨z⟩ := Arrows.exponential_bridge f ha
  exact ⟨(x.trans z).trans y.symm⟩

end RenewalSymmetry
