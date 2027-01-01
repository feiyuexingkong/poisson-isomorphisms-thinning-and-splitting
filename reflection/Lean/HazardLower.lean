module

public import HazardUpper
public import LowerPatch

@[expose] public section

/-! # Tail subsolution using the excess mass of the double tilt -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

variable {A B : Measure ℝ} {u v a c w L : ℝ}

lemma exp_factor (a w t : ℝ) :
    Real.exp (-a*t) = Real.exp (-(a+a)*t) * (Real.exp (a*w) * Real.exp (a*(t-w))) := by
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

lemma subsolution_algebra {x y l r p q : ℝ}
    (vy : 0 ≤ y)
    (e : x = y * (l*r)) (b : 1 + l * (r*p) ≤ q) :
    x + y ≤ x * (1-p) + y * q := by
  subst x
  linarith only [mul_le_mul_of_nonneg_left b vy]

lemma Seed.lower_pointwise (h : Seed A B u v a c) (t : ℝ) (ht : w ≤ t)
    (gain : 1 + Real.exp (a*w) * (tiltLaw B (a+a)).real (Ioi (t-w)) ≤
      (tiltLaw B (a+a)).real (Iic (t-w))) :
    profile a w t + profile (a+a) w t ≤ lifted B a w t + lifted B (a+a) w t := by
  have := h.tilt_probability
  have := h.double_finite
  rw [profile,profile,ite_eq_left ht,ite_eq_left ht,lifted,lifted,tilt_cdf (B := B) (a := a)]
  apply subsolution_algebra (Real.exp_pos _).le (exp_factor a w t)
  exact le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (double_tail h.tilt (t-w)) (Real.exp_pos _).le)) gain

def lowerLaw (a w : ℝ) := envelope a w + envelope (a+a) w

lemma lower_finite (ha : 0 < a) (w : ℝ) : IsFiniteMeasure (lowerLaw a w) := by
  have := envelope_finite ha w
  have := envelope_finite (add_pos ha ha) w
  unfold lowerLaw
  infer_instance

lemma lower_pdf (ha : 0 < a) (hw : 0 ≤ w) :
    PDF (lowerLaw a w) (fun t => profile a w t + profile (a+a) w t) :=
  (envelope_pdf ha hw).add (envelope_pdf (add_pos ha ha) hw)

lemma Seed.lower_convolution [IsFiniteMeasure B] (h : Seed A B u v a c) (hw : 0 ≤ w) :
    PDF (B ∗ lowerLaw a w) (fun t => lifted B a w t + lifted B (a+a) w t) := by
  have := h.tilt_probability
  have := h.double_finite
  have := envelope_finite h.tilt w
  have := envelope_finite (add_pos h.tilt h.tilt) w
  rw [lowerLaw,Measure.conv_add]
  exact (convolution_envelope h.tilt hw).add (convolution_envelope (add_pos h.tilt h.tilt) hw)

end RenewalSymmetry.Hazard
