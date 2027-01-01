module

public import HazardEnvelope

@[expose] public section

/-! # A density formula after exponential tilting -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

variable {A B : Measure ℝ} {u v a c w : ℝ}

def lifted (B : Measure ℝ) (a w t : ℝ) : ℝ :=
  Real.exp (-a*t) * (tiltLaw B a).real (Iic (t-w))

lemma lifted_eq [IsFiniteMeasure (tiltLaw B a)] (w : ℝ) :
    lifted B a w = blend B (profile a w) := by
  funext t
  rw [lifted,tilt_interval measurableSet_Iic,← integral_const_mul,
    ← integral_indicator measurableSet_Iic,blend]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change (Iic (t-w)).indicator (fun z => Real.exp (-a*t) * Real.exp (a*z)) y = profile a w (t-y)
  by_cases e : y ≤ t-w
  · rw [indicator_of_mem (mem_Iic.mpr e),profile,ite_eq_left (by linarith),← Real.exp_add]
    congr 1
    ring
  · rw [indicator_of_notMem (mt mem_Iic.mp e),profile,ite_eq_right (by linarith)]

lemma measurable_lifted [IsFiniteMeasure (tiltLaw B a)] (w : ℝ) :
    Measurable (lifted B a w) := by
  have m : Monotone (fun t => (tiltLaw B a).real (Iic t)) :=
    fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
  exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
    (m.measurable.comp (measurable_id.sub measurable_const))

lemma convolution_envelope [IsFiniteMeasure B] [IsFiniteMeasure (tiltLaw B a)]
    (ha : 0 < a) (hw : 0 ≤ w) : PDF (B ∗ envelope a w) (lifted B a w) := by
  have := envelope_finite ha w
  rw [lifted_eq]
  exact (envelope_pdf ha hw).convolution (profile_le ha hw)
    ((lifted_eq (B := B) (a := a) w) ▸ measurable_lifted w)

lemma tilt_cdf [IsProbabilityMeasure (tiltLaw B a)] (x : ℝ) :
    (tiltLaw B a).real (Iic x) = 1 - (tiltLaw B a).real (Ioi x) := by
  rw [← compl_Ioi,measureReal_compl measurableSet_Ioi,probReal_univ]

lemma Seed.cdf_zero (h : Seed A B u v a c) {x : ℝ} (hx : x ≤ 0) :
    (tiltLaw B a).real (Iic x) = 0 := by
  have t : ∀ᵐ y ∂tiltLaw B a, 0 < y := (withDensity_absolutelyContinuous B _).ae_le h.support
  have z : tiltLaw B a (Iic x) = 0 :=
    measure_mono_null (fun _ hy => not_lt.mpr ((mem_Iic.mp hy).trans hx)) (ae_iff.mp t)
  rw [Measure.real,z,ENNReal.toReal_zero]

lemma first_probability [IsProbabilityMeasure (A+B)] (ne : A ≠ 0) :
    IsProbabilityMeasure (firstLaw A B) := by
  have := isFiniteMeasure_of_le (A+B) (show A ≤ A+B from Measure.le_add_right le_rfl)
  have := isFiniteMeasure_of_le (A+B) (show B ≤ A+B from Measure.le_add_left le_rfl)
  have ha : 0 < (A univ).toReal :=
    ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp ne) (measure_ne_top _ _)
  have e : (A univ).toReal + (B univ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← add_apply,measure_univ,ENNReal.toReal_one]
  exact probability ha ENNReal.toReal_nonneg e (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

end RenewalSymmetry.Hazard
