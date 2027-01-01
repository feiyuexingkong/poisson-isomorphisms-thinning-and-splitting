module

public import CodeBridge
public import CodeDiffuse

@[expose] public section

/-! # Stationary isomorphisms for arrow generation and entire-record compression -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Arrows

open Segment Palm Palm.Line UniversalPoisson.Codes


abbrev markedRenewal (F : Measure ℝ) := renewal (F.prod unitLaw) Prod.fst
abbrev scalarView := view (Prod.fst : ℝ × ℝ → ℝ) id
abbrev arrowView := view letterLen letterRev
abbrev segmentView := view (duration letterLen) (reflected letterRev)

variable {F D : Measure ℝ} [IsProbabilityMeasure F]

lemma letter_mean (h : D ≤ F) :
    mean (letterLaw F D) letterLen = mean F id := by
  apply mean_of_mp (letter_length h) measurable_id
  exact Eventually.of_forall fun _ => rfl

lemma letter_positive (h : D ≤ F) (p : ∀ᵐ x ∂F, 0 < x) :
    ∀ᵐ a ∂letterLaw F D, 0 < letterLen a :=
  (letter_length h).quasiMeasurePreserving.ae p

variable [NullSingletonClass F]

/-- The gap already carries one independent scalar. Produce a directed
arrow and a fresh independent residual on the same interval. -/
theorem color_bridge (h : D ≤ F) (hp : ∀ᵐ x ∂F, 0 < x) :
    Nonempty (Bridge scalarView arrowView
      (markedRenewal F) (renewal (letterLaw F D) letterLen)) := by
  let := letter_prob h
  obtain ⟨c⟩ := letter_compression h
  exact ⟨(c.stationary letterLen_meas (letter_reverse h) (fun _ => rfl)
    letterRev_inv (letter_length h).map_eq inferInstance hp).symm⟩

/-- On the coarser stationary renewal process, put the entire ordered
segment into a single independent scalar, retaining the actual total. -/
theorem compression_bridge (h : D ≤ F) (ne : D ≠ 0) (hp : ∀ᵐ x ∂F, 0 < x) :
    Nonempty (Bridge segmentView scalarView
      (renewal (pieceLaw F D) (duration letterLen)) (markedRenewal (gapLaw F D))) := by
  let := piece_prob h ne
  let := gapLaw_prob h ne
  obtain ⟨c⟩ := piece_compression h ne
  exact ⟨c.stationary (duration_meas letterLen_meas) (piece_reverse h ne)
    (duration_reflected (φ := letterRev) (len := letterLen) (fun _ => rfl))
    (reflected_involutive letterRev_inv) (piece_length h ne).map_eq
    (boundary_diffuse h) (boundary_positive h ne hp)⟩

end RenewalSymmetry.Arrows
