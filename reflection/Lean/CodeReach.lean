module

public import CodeMarkedBridge

@[expose] public section

/-! # A common boundary process gives a marked isomorphism on both sides -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Arrows

open Segment Palm Palm.Line UniversalPoisson.Codes


variable {F U A C : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure U]

/-- Extract the actual common marginal from equality of the two-sided
boundary laws. The same gap law is used on both sides of the isomorphism. -/
lemma common_gaps (q : Coarsens F U) :
    ∃ A C : Measure ℝ, A ≤ F ∧ C ≤ U ∧ A ≠ 0 ∧ C ≠ 0 ∧ gapLaw F A = gapLaw U C := by
  obtain ⟨A,C,a,c,na,nc,e⟩ := q
  let := draw_prob a
  let := draw_prob c
  let := gapLaw_prob a na
  let := gapLaw_prob c nc
  refine ⟨A,C,a,c,na,nc,?_⟩
  unfold boundaryLaw at e
  rw [(lengths_law a na).map_eq,(lengths_law c nc).map_eq] at e
  calc gapLaw F A
    _ = (Palm.Line.iid (gapLaw F A)).map (fun x => x 0) := (iid_eval _ 0).map_eq.symm
    _ = (Palm.Line.iid (gapLaw U C)).map (fun x => x 0) := by
      exact congrArg (fun ρ : Measure (Series ℝ) => ρ.map (fun x => x 0)) e
    _ = gapLaw U C := (iid_eval _ 0).map_eq

variable [NullSingletonClass F] [NullSingletonClass U]

theorem common_bridge (q : Coarsens F U) (hp : ∀ᵐ x ∂F, 0 < x) (ht : mean F id ≠ ∞)
    (up : ∀ᵐ x ∂U, 0 < x) (ut : mean U id ≠ ∞) :
    Nonempty (Bridge scalarView scalarView (markedRenewal F) (markedRenewal U)) := by
  obtain ⟨A,C,a,c,na,nc,e⟩ := common_gaps q
  obtain ⟨f⟩ := marked_bridge a na hp ht
  obtain ⟨g⟩ := marked_bridge c nc up ut
  rw [e] at f
  exact ⟨f.trans g.symm⟩

theorem first_success_bridge (q : Hazard.Reaches F U)
    (hp : ∀ᵐ x ∂F, 0 < x) (ht : mean F id ≠ ∞)
    (up : ∀ᵐ x ∂U, 0 < x) (ut : mean U id ≠ ∞) :
    Nonempty (Bridge scalarView scalarView (markedRenewal F) (markedRenewal U)) :=
  common_bridge (coarsening hp q) hp ht up ut

end RenewalSymmetry.Arrows
