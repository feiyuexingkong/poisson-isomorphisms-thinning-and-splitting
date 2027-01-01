module

public import CodeNoise
public import SegmentParsing
public import ThreeColours

@[expose] public section

/-! # The arrow experiment with its unused uniform residual -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Arrows

open Segment UniversalPoisson.Codes


abbrev Letter := Draw × ℝ
abbrev letterLen : Letter → ℝ := Prod.fst ∘ Prod.fst
abbrev letterRev : Letter → Letter := Prod.map flip id
abbrev letterLaw (F D : Measure ℝ) := (draw F D).prod unitLaw
abbrev pieceLaw (F D : Measure ℝ) := law (letterLaw F D) (marked left) (marked right)

lemma letterLen_meas : Measurable letterLen := measurable_fst.comp measurable_fst
lemma letterRev_inv : Involutive letterRev := by
  rintro ⟨⟨a,b⟩,c⟩
  simp [letterRev,flip]

lemma flip_marked_left : letterRev ⁻¹' marked left = marked right := by
  ext x
  exact Set.ext_iff.mp flip_left x.1

lemma flip_marked_right : letterRev ⁻¹' marked right = marked left := by
  ext x
  exact Set.ext_iff.mp flip_right x.1

variable {F D : Measure ℝ} [IsProbabilityMeasure F]

lemma letter_prob (h : D ≤ F) : IsProbabilityMeasure (letterLaw F D) := by
  let := draw_prob h
  infer_instance

lemma letter_length (h : D ≤ F) : MeasurePreserving letterLen (letterLaw F D) F := by
  have m : MeasurePreserving Prod.fst (draw F D) F := ⟨measurable_fst,marginal h⟩
  exact m.comp measurePreserving_fst

lemma letter_reverse (h : D ≤ F) :
    MeasurePreserving letterRev (letterLaw F D) (letterLaw F D) := by
  let := draw_prob h
  exact (flip_draw F D).prod (MeasurePreserving.id unitLaw)

lemma letter_colors (h : D ≤ F) (ne : D ≠ 0) :
    Colors (letterLaw F D) (marked left) (marked right) :=
  (decorated h ne).toColors.marked

lemma letter_parsing (h : D ≤ F) (ne : D ≠ 0) :
    Palm.Line.Parsing (letterLaw F D) (pieceLaw F D)
      (boundary (marked left) (marked right)) letterRev := by
  let := letter_prob h
  exact parsing (letter_colors h ne) flip_marked_left flip_marked_right

lemma piece_prob (h : D ≤ F) (ne : D ≠ 0) : IsProbabilityMeasure (pieceLaw F D) := by
  let := letter_prob h
  exact law_prob (letter_colors h ne)

lemma piece_length (h : D ≤ F) (ne : D ≠ 0) :
    MeasurePreserving (duration letterLen) (pieceLaw F D) (gapLaw F D) := by
  let := draw_prob h
  exact marked_duration (decorated h ne).toColors measurable_fst

lemma piece_reverse (h : D ≤ F) (ne : D ≠ 0) :
    MeasurePreserving (reflected letterRev) (pieceLaw F D) (pieceLaw F D) := by
  let := letter_prob h
  exact reflection_law (letter_colors h ne) (letter_reverse h) flip_marked_left flip_marked_right

/-- Use the same conditional atomless code for the arrow and residual at a
single gap. This avoids evaluating or inverting the Radon–Nikodym derivative. -/
theorem letter_compression (h : D ≤ F) :
    Nonempty (Compression (letterLaw F D) letterLen) := by
  let := letter_prob h
  let := draw_prob h
  have m : MeasurePreserving Prod.fst (draw F D) F := ⟨measurable_fst,marginal h⟩
  apply compression_exists letterLen_meas measurable_snd
  rw [(letter_length h).map_eq]
  exact (m.prod (MeasurePreserving.id unitLaw)).map_eq

/-- The encoder stores the actual full record of lengths, arrows and
residuals, and keeps exactly the total length as its first output. -/
theorem piece_compression (h : D ≤ F) (ne : D ≠ 0) :
    Nonempty (Compression (pieceLaw F D) (duration letterLen)) := by
  let := draw_prob h
  exact record_compression (decorated h ne).toColors measurable_fst

end RenewalSymmetry.Arrows
