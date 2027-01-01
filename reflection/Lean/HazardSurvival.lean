module

public import HazardBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

@[expose] public section

/-!
# Laplace transform of the survival function

Tonelli's theorem applies directly to the region 0 < t < x. Only the
probability and positive support assumptions on the gap law are needed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

variable {J : Measure ℝ} {z : ℝ}

lemma test_lt_one (hz : 0 < z) {x : ℝ} (hx : 0 < x) : test z x < 1 := by
  have e := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hz) hx)
  simpa only [test,ENNReal.ofReal_one] using
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr e

lemma ltVal_le_mass (h : ∀ᵐ x ∂J, 0 < x) (hz : 0 < z) : ltVal z J ≤ J univ := by
  calc
    ltVal z J ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂J :=
      lintegral_mono_ae (h.mono fun _ hx => (test_lt_one hz hx).le)
    _ = _ := by simp

lemma ltVal_lt_mass [IsFiniteMeasure J] (h : ∀ᵐ x ∂J, 0 < x) (ne : J ≠ 0)
    (hz : 0 < z) : ltVal z J < J univ := by
  have v := ltVal_le_mass h hz
  calc
    ltVal z J < ∫⁻ _x, (1 : ℝ≥0∞) ∂J := lintegral_strict_mono ne
      aemeasurable_const (ne_top_of_le_ne_top (measure_ne_top J _) v)
      (h.mono fun _ hx => test_lt_one hz hx)
    _ = _ := by simp

lemma test_interval (hz : 0 < z) {x : ℝ} (hx : 0 < x) :
    (∫⁻ t in Ioo 0 x, test z t) =
      ENNReal.ofReal z⁻¹ * (1 - test z x) := by
  have m : IntegrableOn (fun t : ℝ => Real.exp (-z*t)) (Ioc 0 x) volume :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).integrableOn_Ioc
  have eval : (∫ t in (0:ℝ)..x, Real.exp (-z*t)) = z⁻¹ * (1 - Real.exp (-z*x)) := by
    rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hz.ne'),
      integral_exp,mul_zero,Real.exp_zero,smul_eq_mul,inv_neg]
    ring
  rw [intervalIntegral.integral_of_le hx.le] at eval
  unfold test
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal m (Eventually.of_forall fun _ => (Real.exp_pos _).le),
    eval,ENNReal.ofReal_mul (by positivity : 0 ≤ z⁻¹),ENNReal.ofReal_sub _ (Real.exp_pos _).le,
    ENNReal.ofReal_one]

def strip (z t x : ℝ) : ℝ≥0∞ := if 0 < t ∧ t < x then test z t else 0

lemma strip_measurable (z : ℝ) : Measurable (Function.uncurry (strip z)) := by
  apply Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_snd)) _ measurable_const
  exact (test_meas z).comp measurable_fst

lemma strip_point (hz : 0 < z) {x : ℝ} (hx : 0 < x) :
    (∫⁻ t, strip z t x) = ENNReal.ofReal z⁻¹ * (1 - test z x) := by
  rw [← test_interval hz hx, ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr_ae
  exact Eventually.of_forall fun t => by simp [strip,indicator]

lemma strip_tail (J : Measure ℝ) (z t : ℝ) :
    (∫⁻ x, strip z t x ∂J) = if 0 < t then test z t * J (Ioi t) else 0 := by
  by_cases ht : 0 < t
  · have w : strip z t = (Ioi t).indicator (fun _ : ℝ => test z t) := by
      ext x
      simp [strip,ht,indicator]
    rw [ite_eq_left ht,w,lintegral_indicator measurableSet_Ioi,setLIntegral_const]
  · simp [strip,ht]

variable [IsProbabilityMeasure J]

lemma ltVal_lt (h : ∀ᵐ x ∂J, 0 < x) (hz : 0 < z) : ltVal z J < 1 := by
  simpa using ltVal_lt_mass h (IsProbabilityMeasure.ne_zero _) hz

lemma real_lt (h : ∀ᵐ x ∂J, 0 < x) (hz : 0 < z) : (ltVal z J).toReal < 1 := by
  have p := ltVal_lt h hz
  simpa using (ENNReal.toReal_lt_toReal (ne_top_of_lt p) ENNReal.one_ne_top).mpr p

theorem survival_transform (h : ∀ᵐ x ∂J, 0 < x) (hz : 0 < z) :
    (∫⁻ t : ℝ, if 0 < t then test z t * J (Ioi t) else 0) =
      ENNReal.ofReal ((1 - (ltVal z J).toReal) / z) := by
  have p := ltVal_lt h hz
  have v : (∫⁻ x, test z x ∂J) ≠ ∞ := ne_top_of_lt p
  calc
    _ = ∫⁻ t, ∫⁻ x, strip z t x ∂J := by simp_rw [strip_tail]
    _ = ∫⁻ x, ∫⁻ t, strip z t x ∂volume ∂J :=
      lintegral_lintegral_swap (strip_measurable z).aemeasurable
    _ = ∫⁻ x, ENNReal.ofReal z⁻¹ * (1 - test z x) ∂J :=
      lintegral_congr_ae (h.mono fun _ hx => strip_point hz hx)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_sub (test_meas z) v
        (h.mono fun _ hx => (test_lt_one hz hx).le),
        div_eq_inv_mul,ENNReal.ofReal_mul (by positivity : 0 ≤ z⁻¹),
        ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,ENNReal.ofReal_one,
        ENNReal.ofReal_toReal (ne_top_of_lt p)]
      simp [ltVal]

end RenewalSymmetry.Hazard
