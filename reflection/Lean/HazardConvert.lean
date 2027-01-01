module

public import HazardBridge

@[expose] public section

/-! # Exponential measure bounds imply two-sided hazard bounds -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

variable {J P A B : Measure ℝ} {u v a c w k K : ℝ}

lemma survival_mono [IsFiniteMeasure P] (h : J ≤ P) (t : ℝ) :
    survival J t ≤ survival P t := ENNReal.toReal_mono (measure_ne_top _ _) (h (Ioi t))

lemma survival_upper (ha : 0 < a) (hK : 0 < K)
    (h : J ≤ ENNReal.ofReal K • envelope a 0) {t : ℝ} (ht : 0 ≤ t) :
    survival J t ≤ K * a⁻¹ * Real.exp (-a*t) := by
  have := envelope_finite ha 0
  have := finite_smul_ofReal (envelope a 0) K
  apply le_trans (survival_mono h t)
  rw [survival_smul _ hK.le,envelope_survival ha le_rfl ht,mul_assoc]

lemma survival_lower [IsFiniteMeasure J] (ha : 0 < a) (hw : 0 < w) (hk : 0 < k)
    (h : ENNReal.ofReal k • envelope a w ≤ J) {t : ℝ} (ht : 0 ≤ t) :
    k * a⁻¹ * Real.exp (-a*w) * Real.exp (-a*t) ≤ survival J t := by
  refine le_trans ?_ ((survival_mono h (w+t)).trans
    (survival_antitone J (le_add_of_nonneg_left hw.le)))
  rw [survival_smul _ hk.le,envelope_survival ha hw.le (le_add_of_nonneg_right ht),
    mul_add,Real.exp_add]
  exact le_of_eq (by ring)

theorem bounds_of_envelopes [IsFiniteMeasure J]
    (p : ∀ᵐ t ∂J, 0 < t) (ha : 0 < a) (hw : 0 < w) (hk : 0 < k) (hK : 0 < K)
    (upper : J ≤ ENNReal.ofReal K • envelope a 0)
    (lower : ENNReal.ofReal k • envelope a w ≤ J) :
    ∃ f : ℝ → ℝ, Bounds J f (K / (k * a⁻¹ * Real.exp (-a*w))) (k / (K * a⁻¹)) w := by
  have eu := (envelope_pdf ha (le_refl (0:ℝ))).smul hK.le
  have el := (envelope_pdf ha hw.le).smul hk.le
  obtain ⟨f,hf⟩ := exists_pdf (upper.absolutelyContinuous.trans eu.ac)
  refine ⟨f,p,hf.law,hf.measurable,Eventually.of_forall hf.nonneg,?_,?_⟩
  · filter_upwards [hf.ae_of_le eu upper] with t ht e
    have q : 0 < k * a⁻¹ * Real.exp (-a*w) := by positivity
    refine ht.trans ?_
    rw [profile,ite_eq_left e]
    apply le_trans _ (mul_le_mul_of_nonneg_left (survival_lower ha hw hk lower e)
      (div_pos hK q).le)
    rw [← mul_assoc,div_mul_cancel₀ _ q.ne']
  · filter_upwards [el.ae_of_le hf lower] with t ht e
    have q : 0 < K * a⁻¹ := by positivity
    refine le_trans ?_ ht
    rw [profile,ite_eq_left e.le]
    apply le_trans (mul_le_mul_of_nonneg_left (survival_upper ha hK upper (hw.trans e).le)
      (div_pos hk q).le)
    rw [← mul_assoc,div_mul_cancel₀ _ q.ne']

theorem Seed.bounds [IsProbabilityMeasure (A+B)] (h : Seed A B u v a c) :
    ∃ (f : ℝ → ℝ) (K l d : ℝ), 0 < K ∧ 0 < l ∧ 0 < d ∧ Bounds (firstLaw A B) f K l d := by
  have := first_probability (B := B) h.nonzero
  have := isFiniteMeasure_of_le (A+B) (show B ≤ A+B from Measure.le_add_left le_rfl)
  obtain ⟨M,hM,up⟩ := h.upper
  obtain ⟨w,m,hw,hm,lo⟩ := h.lower
  have pos := positive_first (ae_mono h.common h.support) h.support
  have ha := h.tilt
  obtain ⟨f,b⟩ := bounds_of_envelopes pos ha hw hm hM up lo
  exact ⟨f,_,_,w,by positivity,by positivity,hw,b⟩

end RenewalSymmetry.Hazard
