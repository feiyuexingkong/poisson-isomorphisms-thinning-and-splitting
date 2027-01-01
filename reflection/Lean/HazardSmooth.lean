module

public import HazardBlend

@[expose] public section

/-!
# Densities of convolutions and mixtures over the internal sum of a segment
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

variable {P J : Measure ℝ} {f : ℝ → ℝ} {C : ℝ}

lemma PDF.norm_le (h : PDF J f) (b : ∀ x, f x ≤ C) (x : ℝ) : ‖f x‖ ≤ C := by
  rw [Real.norm_eq_abs,abs_of_nonneg (h.nonneg x)]
  exact b x

lemma PDF.shift [IsFiniteMeasure P] (h : PDF J f) (b : ∀ x, f x ≤ C) (x : ℝ) :
    Integrable (fun y => f (x-y)) P :=
  (integrable_const C).mono' (h.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ => h.norm_le b _)

lemma PDF.blend_bound [IsFiniteMeasure P] (h : PDF J f) (b : ∀ x, f x ≤ C) (x : ℝ) :
    blend P f x ≤ P.real univ * C := by
  have v := integral_mono (h.shift (P := P) b x) (integrable_const C) (fun _ => b _)
  rwa [integral_const,smul_eq_mul] at v

lemma PDF.translate (h : PDF J f)
    {u : ℝ → ℝ≥0∞} (hu : Measurable u) (y : ℝ) :
    (∫⁻ t, u (y+t) ∂J) = ∫⁻ x, ENNReal.ofReal (f (x-y)) * u x := by
  rw [h.law,lintegral_withDensity_eq_lintegral_mul _ h.measurable.ennreal_ofReal
    (show Measurable (fun t : ℝ => u (y+t)) from hu.comp (measurable_const.add measurable_id)),
    ← lintegral_add_left_eq_self (fun x => ENNReal.ofReal (f (x-y)) * u x) y]
  simp only [Pi.mul_apply,add_sub_cancel_left]

lemma PDF.blend_lintegral [IsFiniteMeasure P] [IsFiniteMeasure J]
    (h : PDF J f) (b : ∀ x, f x ≤ C) {u : ℝ → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ t, u t ∂P ∗ J) = ∫⁻ x, ENNReal.ofReal (blend P f x) * u x := by
  rw [Measure.lintegral_conv hu]
  simp_rw [h.translate hu]
  have m : Measurable (Function.uncurry fun y x : ℝ => ENNReal.ofReal (f (x-y)) * u x) :=
    (h.measurable.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal.mul
      (hu.comp measurable_snd)
  rw [lintegral_lintegral_swap m.aemeasurable]
  apply lintegral_congr
  intro x
  rw [lintegral_mul_const _ (show Measurable (fun y : ℝ => ENNReal.ofReal (f (x-y))) from
      (h.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal),blend,
    ofReal_integral_eq_lintegral_ofReal (h.shift b x)
      (Eventually.of_forall fun _ => h.nonneg _)]

theorem PDF.convolution [IsFiniteMeasure P] [IsFiniteMeasure J]
    (h : PDF J f) (b : ∀ x, f x ≤ C) (m : Measurable (blend P f)) :
    PDF (P ∗ J) (blend P f) := by
  refine ⟨m,fun x => integral_nonneg (fun _ => h.nonneg _),?_⟩
  ext1 s hs
  have a : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs,
    lintegral_withDensity_eq_lintegral_mul _ m.ennreal_ofReal a]
  exact h.blend_lintegral b a

theorem PDF.continuous_convolution [IsFiniteMeasure P] [IsFiniteMeasure J]
    (h : PDF J f) (hC : 0 < C) (b : ∀ x, f x ≤ C) (m : Continuous (blend P f)) :
    ContinuousPDF (P ∗ J) := by
  refine ⟨_,P.real univ * C + 1,h.convolution b m.measurable,m,?_,?_⟩
  · have u : 0 ≤ P.real univ := measureReal_nonneg
    positivity
  · exact fun x => (h.blend_bound b x).trans (le_add_of_nonneg_right zero_le_one)

theorem BoundedPDF.smooth [IsFiniteMeasure P] [IsFiniteMeasure J]
    (u : BoundedPDF P) (v : BoundedPDF J) : ContinuousPDF (P ∗ J) := by
  obtain ⟨_,_,p,w,y⟩ := u
  obtain ⟨_,_,q,z,b⟩ := v
  exact q.continuous_convolution z b (blend_smooth w (p.domination y) q.integrable)

theorem ContinuousPDF.mix [IsFiniteMeasure P] [IsFiniteMeasure J]
    (v : ContinuousPDF J) : ContinuousPDF (P ∗ J) := by
  obtain ⟨_,_,q,m,z,b⟩ := v
  exact q.continuous_convolution z b (blend_continuous m (q.norm_le b))

end RenewalSymmetry.Hazard
