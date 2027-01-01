module

public import CodeReach
public import HazardChain

@[expose] public section

/-! # Marked isomorphism to an arbitrary exponential renewal law -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Arrows

open Segment Palm Palm.Line UniversalPoisson.Codes


open Hazard

variable {F U : Measure ℝ} {a : ℝ}

lemma data_diffuse (f : GapData F) : NullSingletonClass F :=
  ⟨fun x => f.ac (measure_singleton x)⟩

/-- No positivity, diffuseness, or finite mean assumption on the terminal
distribution needs to be supplied in the renewal chain. -/
theorem reaches_bridge (f : GapData F) (r : Reaches F U) :
    Nonempty (Bridge scalarView scalarView (markedRenewal F) (markedRenewal U)) := by
  have u := f.reaches r
  let := f.probability
  let := u.probability
  let := data_diffuse f
  let := data_diffuse u
  exact first_success_bridge r f.support f.finite_mean u.support u.finite_mean

theorem exponential_bridge (f : GapData F) (ha : 0 < a) :
    Nonempty (Bridge scalarView scalarView
      (markedRenewal F) (markedRenewal (exponential a))) := by
  let := f.probability
  let := data_diffuse f
  obtain ⟨D,U,V,h,ne,r,s,t,q,u,_,b⟩ := renewal_chain F f.support f.ac f.moment ha
  obtain ⟨p⟩ := marked_bridge h ne f.support f.finite_mean
  obtain ⟨w⟩ := reaches_bridge q r
  obtain ⟨x⟩ := reaches_bridge u s
  obtain ⟨y⟩ := reaches_bridge b t
  exact ⟨((p.trans w).trans x).trans y.symm⟩

/-- Two regular interval laws have a common marked exponential model. -/
theorem marked_isomorphism (f : GapData F) (u : GapData U) :
    Nonempty (Bridge scalarView scalarView (markedRenewal F) (markedRenewal U)) := by
  obtain ⟨a⟩ := exponential_bridge f zero_lt_one
  obtain ⟨b⟩ := exponential_bridge u zero_lt_one
  exact ⟨a.trans b.symm⟩

end RenewalSymmetry.Arrows
