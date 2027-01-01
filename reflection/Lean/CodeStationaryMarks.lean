module

public import CodeArrows

@[expose] public section

/-! # Stationary marking is independent of the full unmarked point configuration -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


open RenewalSymmetry.Palm RenewalSymmetry.Palm.Line UniversalPoisson.Codes

/-- The phase stays with the original configuration. The independent marks
are supplied by a separate two-sided sequence. -/
lemma independent_phase {B : Type*} [MeasurableSpace B]
    (μ : Measure E) [SFinite μ] (ν : Measure B) [IsProbabilityMeasure ν] {s : E → ℝ}
    (ms : Measurable s) :
    MeasurePreserving (fun p : (E × ℝ) × B => ((p.1.1,p.2),p.1.2))
      ((suspend μ s).prod ν) (suspend (μ.prod ν) (s ∘ Prod.fst)) := by
  let f := fun p : (E × ℝ) × B => ((p.1.1,p.2),p.1.2)
  have m : MeasurePreserving f ((μ.prod (volume : Measure ℝ)).prod ν)
      ((μ.prod ν).prod volume) := by
    have a := measurePreserving_prodAssoc μ (volume : Measure ℝ) ν
    have b := (MeasurePreserving.id μ).prod
      (show MeasurePreserving Prod.swap ((volume : Measure ℝ).prod ν) (ν.prod volume) from
        Measure.measurePreserving_swap)
    have d := MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ν (volume : Measure ℝ))
    exact d.comp (b.comp a)
  have key : f ⁻¹' strip (s ∘ Prod.fst) = strip s ×ˢ (univ : Set B) := by
    ext x
    simp [f,strip]
  have d := m.restrict_preimage (strip_meas (ms.comp measurable_fst))
  rw [key,← Measure.restrict_prod_eq_prod_univ] at d
  have z : mean (μ.prod ν) (s ∘ Prod.fst) = mean μ s :=
    mean_of_mp measurePreserving_fst ms (Eventually.of_forall fun _ => rfl)
  rw [suspend,suspend,z,Measure.prod_smul_left]
  exact d.smul_measure _

def decorateTape (x u : Series ℝ) (i : ℤ) := (x i,u i)
def decorateState (p : State ℝ) (u : Series ℝ) : State (ℝ × ℝ) :=
  (decorateTape p.1 u,p.2)

lemma decorateTape_law (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (uncurry decorateTape)
      ((Palm.Line.iid ν).prod (Palm.Line.iid unitLaw)) (Palm.Line.iid (ν.prod unitLaw)) :=
  ⟨by unfold decorateTape uncurry;fun_prop,
    Measure.infinitePi_prod_infinitePi (fun _ : ℤ => ν) (ν := fun _ => unitLaw)⟩

/-- Conditional on all boundary points, even after forming the stationary
renewal process, the extra scalar on every interval is a fresh independent U. -/
theorem decorateState_law (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (uncurry decorateState)
      ((renewal ν id).prod (Palm.Line.iid unitLaw)) (Arrows.markedRenewal ν) := by
  have d := independent_phase (Palm.Line.iid ν) (Palm.Line.iid unitLaw)
    (roof_meas measurable_id)
  have h := suspend_map (decorateTape_law ν) ((roof_meas measurable_id).comp measurable_fst)
    (roof_meas measurable_fst) (Eventually.of_forall fun _ => rfl)
  exact h.comp d

end RenewalSymmetry.Segment
