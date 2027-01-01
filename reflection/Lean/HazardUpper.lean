module

public import HazardLifted

@[expose] public section

/-! # A supersolution covering the whole support of the success measure -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

variable {A B : Measure ℝ} {u v a c K : ℝ}

lemma Seed.success_pdf (h : Seed A B u v a c) :
    PDF A ((Ioo u v).indicator fun _ => c) := by
  rw [h.success]
  exact PDF.uniform measurableSet_Ioo h.height.le

lemma Seed.upper_pointwise (h : Seed A B u v a c) (k : 0 < K)
    (eq : K * (Real.exp (-a*v) * (tiltLaw B a).real (Ioi v)) = c) (x : ℝ) :
    (Ioo u v).indicator (fun _ => c) x + K * lifted B a 0 x ≤ K * profile a 0 x := by
  have := h.tilt_probability
  rw [lifted,sub_zero,profile]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx,tilt_cdf]
    have b : (Ioo u v).indicator (fun _ => c) x ≤
        K * (Real.exp (-a*x) * (tiltLaw B a).real (Ioi x)) := by
      by_cases hm : x ∈ Ioo u v
      · rw [indicator_of_mem hm,← eq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm.2.le (neg_nonpos.mpr h.tilt.le)))
          (measureReal_mono (Ioi_subset_Ioi hm.2.le)) measureReal_nonneg
          (Real.exp_pos _).le) k.le
      · rw [indicator_of_notMem hm]
        exact mul_nonneg k.le (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
    linarith only [b]
  · have hn : x ∉ Ioo u v := fun hx' => hx (h.start.trans hx'.1).le
    rw [indicator_of_notMem hn,ite_eq_right hx,h.cdf_zero (le_of_not_ge hx)]
    simp

theorem Seed.upper [IsProbabilityMeasure (A+B)] (h : Seed A B u v a c) :
    ∃ K : ℝ, 0 < K ∧ firstLaw A B ≤ ENNReal.ofReal K • envelope a 0 := by
  have := isFiniteMeasure_of_le (A+B) (show A ≤ A+B from Measure.le_add_right le_rfl)
  have := isFiniteMeasure_of_le (A+B) (show B ≤ A+B from Measure.le_add_left le_rfl)
  have := first_probability (B := B) h.nonzero
  have := h.tilt_probability
  have := envelope_finite h.tilt 0
  let d := Real.exp (-a*v) * (tiltLaw B a).real (Ioi v)
  have pos : 0 < d := mul_pos (Real.exp_pos _) h.tilt_tail
  let K := c / d
  have k : 0 < K := div_pos h.height pos
  have := finite_smul_ofReal (envelope a 0) K
  refine ⟨K,k,upper_comparison h.small (first_equation A B) ?_⟩
  rw [Measure.conv_smul_right]
  exact (h.success_pdf.add ((convolution_envelope h.tilt le_rfl).smul k.le)).le
    ((envelope_pdf h.tilt le_rfl).smul k.le)
    (h.upper_pointwise k (div_mul_cancel₀ _ pos.ne'))

end RenewalSymmetry.Hazard
