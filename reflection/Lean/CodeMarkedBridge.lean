module

public import CodeArrows
public import PalmParsingBridge

@[expose] public section

/-! # A stationary, local, reflection-equivariant marked renewal coding -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Arrows

open Segment Palm Palm.Line UniversalPoisson.Codes


variable {F D : Measure ℝ} [IsProbabilityMeasure F]

lemma letter_mean_finite (h : D ≤ F) (ht : mean F id ≠ ∞) :
    mean (letterLaw F D) letterLen ≠ ∞ := by rw [letter_mean h];exact ht

lemma gap_mean (h : D ≤ F) (ne : D ≠ 0) (hp : ∀ᵐ x ∂F, 0 < x) (ht : mean F id ≠ ∞) :
    mean (gapLaw F D) id =
      mean F id / Palm.Line.iid (letterLaw F D)
        (boundary (marked Arrows.left) (marked Arrows.right)) := by
  let := letter_prob h
  let := piece_prob h ne
  have b : mean (pieceLaw F D) (duration letterLen) = mean (gapLaw F D) id :=
    mean_of_mp (piece_length h ne) measurable_id (Eventually.of_forall fun _ => rfl)
  rw [← b,(letter_parsing h ne).mean_duration letterLen_meas (letter_positive h hp)
    (letter_mean_finite h ht),letter_mean h]

lemma gap_mean_finite (h : D ≤ F) (ne : D ≠ 0) (hp : ∀ᵐ x ∂F, 0 < x)
    (ht : mean F id ≠ ∞) : mean (gapLaw F D) id ≠ ∞ := by
  rw [gap_mean h ne hp ht]
  exact ENNReal.div_ne_top ht (letter_parsing h ne).positive

/-- All arrows, lengths and scalar residuals are retained in this intermediate
stationary parsing. There is no random choice of a distinguished boundary. -/
theorem arrow_bridge (h : D ≤ F) (ne : D ≠ 0) (hp : ∀ᵐ x ∂F, 0 < x)
    (ht : mean F id ≠ ∞) :
    Nonempty (Bridge arrowView segmentView (renewal (letterLaw F D) letterLen)
      (renewal (pieceLaw F D) (duration letterLen))) := by
  let := letter_prob h
  exact parsing_bridge (letter_parsing h ne) letterLen_meas (letter_positive h hp)
    (letter_mean_finite h ht) (fun _ => rfl)

/-- Section 3.2. The two marked processes have the interval laws F and
gapLaw F D, and in both cases one independent scalar for every interval.
The result applies to every atomless F and every nonzero submeasure D ≤ F. -/
theorem marked_bridge [NullSingletonClass F] (h : D ≤ F) (ne : D ≠ 0)
    (hp : ∀ᵐ x ∂F, 0 < x) (ht : mean F id ≠ ∞) :
    Nonempty (Bridge scalarView scalarView (markedRenewal F) (markedRenewal (gapLaw F D))) := by
  obtain ⟨a⟩ := color_bridge h hp
  obtain ⟨b⟩ := arrow_bridge h ne hp ht
  obtain ⟨c⟩ := compression_bridge h ne hp
  exact ⟨(a.trans b).trans c⟩

end RenewalSymmetry.Arrows
