module

public import CodeDisintegration
public import CodeMarkedBridge

@[expose] public section

/-! # Conditioning on the complete stationary boundary configuration -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Arrows

open Segment Palm Palm.Line UniversalPoisson.Codes


open ProbabilityTheory
variable {F D : Measure ℝ} [IsProbabilityMeasure F]

lemma piece_mean_finite (h : D ≤ F) (ne : D ≠ 0)
    (hp : ∀ᵐ x ∂F, 0 < x) (ht : mean F id ≠ ∞) :
    mean (pieceLaw F D) (duration letterLen) ≠ ∞ := by
  have z : mean (pieceLaw F D) (duration letterLen) = mean (gapLaw F D) id :=
    mean_of_mp (piece_length h ne) measurable_id (Eventually.of_forall fun _ => rfl)
  rw [z]
  exact gap_mean_finite h ne hp ht

lemma piece_positive (h : D ≤ F) (ne : D ≠ 0)
    (hp : ∀ᵐ x ∂F, 0 < x) :
    ∀ᵐ p ∂pieceLaw F D, 0 < duration letterLen p :=
  (piece_length h ne).quasiMeasurePreserving.ae (boundary_positive h ne hp)

theorem stationary_observed (h : D ≤ F) (ne : D ≠ 0) :
    MeasurePreserving (observed (duration letterLen))
      (renewal (pieceLaw F D) (duration letterLen)) (renewal (gapLaw F D) id) := by
  let := piece_prob h ne
  exact suspend_map (iid_map (pieceLaw F D) (piece_length h ne))
    (roof_meas (duration_meas letterLen_meas)) (roof_meas measurable_id)
    (Eventually.of_forall fun _ => rfl)

/-- The data on which the records are conditioned consist of the complete
sequence of adjacent boundary distances and the phase, all visible from
the boundary configuration. Each fiber uses just the corresponding distance. -/
theorem stationary_records (h : D ≤ F) (ne : D ≠ 0)
    (hp : ∀ᵐ x ∂F, 0 < x) (ht : mean F id ≠ ∞) :
    letI := piece_prob h ne
    letI := renewal_probability (duration_meas letterLen_meas)
      (piece_positive h ne hp) (piece_mean_finite h ne hp ht)
    let H := duration letterLen
    ∀ᵐ z ∂renewal (gapLaw F D) id,
      condDistrib Prod.fst (observed H) (renewal (pieceLaw F D) H) z =
        Measure.infinitePi (fun i : ℤ => condDistrib id H (pieceLaw F D) (z.1 i)) := by
  let := piece_prob h ne
  obtain ⟨c⟩ := piece_compression h ne
  rw [← (piece_length h ne).map_eq]
  exact c.stationary_conditional (duration_meas letterLen_meas) (piece_reverse h ne)
    (duration_reflected (φ := letterRev) (len := letterLen) (fun _ => rfl))
    (piece_positive h ne hp) (piece_mean_finite h ne hp ht)

end RenewalSymmetry.Arrows
