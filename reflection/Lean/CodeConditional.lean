module

public import CodeFibers

@[expose] public section

/-! # Atomlessness and reversal invariance at fixed segment duration -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Arrows

open Segment Palm Palm.Line UniversalPoisson.Codes


open ProbabilityTheory

variable {F D : Measure ℝ} [IsProbabilityMeasure F]

/-- The kernel here is obtained from disintegration of the segment law on
actual finite records. Its reflection invariance is an a.e. conclusion. -/
theorem piece_conditioning (h : D ≤ F) (ne : D ≠ 0) :
    letI := piece_prob h ne
    let K := condDistrib id (duration letterLen) (pieceLaw F D)
    ∀ᵐ t ∂gapLaw F D, NullSingletonClass (K t) ∧
      MeasurePreserving (reflected letterRev) (K t) (K t) ∧
      MeasurePreserving residual (K t) unitLaw := by
  let := draw_prob h
  let := piece_prob h ne
  have m := duration_meas letterLen_meas
  have q : (pieceLaw F D).map (fun p => (duration letterLen p,residual p)) =
      ((pieceLaw F D).map (duration letterLen)).prod unitLaw := by
    rw [(piece_length h ne).map_eq]
    exact (residual_total (decorated h ne).toColors measurable_fst).map_eq
  rw [← (piece_length h ne).map_eq]
  exact (residual_diffuse m residual_meas q).and
    ((condition_reflection m (piece_reverse h ne)
      (duration_reflected (φ := letterRev) (len := letterLen) (fun _ => rfl))).and
      (condition_uniform m residual_meas q))

theorem piece_inverse (h : D ≤ F) (ne : D ≠ 0)
    (c : Compression (pieceLaw F D) (duration letterLen)) :
    letI := piece_prob h ne
    let K := condDistrib id (duration letterLen) (pieceLaw F D)
    ∀ᵐ t ∂gapLaw F D,
      (∀ᵐ x ∂K t, duration letterLen x = t) ∧
      MeasurePreserving c.write (K t) unitLaw ∧
      MeasurePreserving (fun u => c.read (t,u)) unitLaw (K t) ∧
      (∀ᵐ x ∂K t, c.read (t,c.write x) = x) ∧
      (∀ᵐ u ∂unitLaw, duration letterLen (c.read (t,u)) = t ∧ c.write (c.read (t,u)) = u) := by
  let := piece_prob h ne
  rw [← (piece_length h ne).map_eq]
  exact c.fiber (duration_meas letterLen_meas)

end RenewalSymmetry.Arrows
