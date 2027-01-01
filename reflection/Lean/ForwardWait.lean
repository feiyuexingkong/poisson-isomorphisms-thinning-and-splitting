module

public import HazardChain
public import PalmRenewal
public import SegmentSides

@[expose] public section

/-! # The forward recurrence time in a stationary exponential renewal process -/

open MeasureTheory Function Set Filter
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Forward

open Hazard Palm Palm.Line


variable {a : ℝ}
lemma turn_gap (x : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r in Ico (0:ℝ) x, f (x-r)) = ∫⁻ y in Ico (0:ℝ) x, f y := by
  have e : (fun r => x-r) ⁻¹' (Ioo 0 x) = Ioo 0 x := by
    ext r
    simp only [mem_preimage,mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  have m := (volume.measurePreserving_sub_left x).restrict_preimage
    (measurableSet_Ioo (a := 0) (b := x))
  rw [e,Measure.restrict_congr_set Ioo_ae_eq_Ico] at m
  exact m.lintegral_comp hf

lemma wait_law (ha : 0 < a) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ∫⁻ r in Ico (0:ℝ) x, f (x-r) ∂volume ∂exponential a) =
      (ENNReal.ofReal a)⁻¹ * ∫⁻ y, f y ∂exponential a := by
  have := exponential_probability ha
  let w (x y : ℝ) := (Ico 0 x).indicator f y
  have mw : Measurable (uncurry w) := by
    exact (hf.comp measurable_snd).indicator ((measurableSet_le measurable_const
      measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst))
  have d : Measurable (fun x => ENNReal.ofReal (exponentialDensity a x)) := by
    unfold exponentialDensity
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_le measurable_const measurable_id)
        (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
        measurable_const)
  calc
    _ = ∫⁻ x, ∫⁻ y, w x y ∂volume ∂exponential a := by
      apply lintegral_congr
      intro x
      rw [turn_gap x hf,← lintegral_indicator measurableSet_Ico]
    _ = ∫⁻ y, ∫⁻ x, w x y ∂exponential a ∂volume :=
      lintegral_lintegral_swap mw.aemeasurable
    _ = _ := by
      conv => rhs; rw [exponential,lintegral_withDensity_eq_lintegral_mul volume d hf,
        ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr ha))]
      apply lintegral_congr
      intro y
      by_cases hy : 0 ≤ y
      · have eq : (fun x => w x y) = (Ioi y).indicator (fun _ => f y) := by
          ext x
          simp [w,indicator,hy]
        have z : exponential a (Ioi y) = ENNReal.ofReal (Real.exp (-a*y)) := by
          rw [← exponential_survival ha hy,survival,Measure.real,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
        rw [eq,lintegral_indicator measurableSet_Ioi,setLIntegral_const,z,Pi.mul_apply,
          exponentialDensity,ite_eq_left hy,ENNReal.ofReal_mul ha.le,← mul_assoc,← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr ha) ENNReal.ofReal_ne_top,
          one_mul,mul_comm]
      · simp [w,indicator,hy,exponentialDensity]

theorem exp_mean (ha : 0 < a) :
    mean (exponential a) id = (ENNReal.ofReal a)⁻¹ := by
  have := exponential_probability ha
  simpa [mean, Real.volume_Ico] using
    (wait_law (f := fun _ => 1) ha measurable_const)

end RenewalSymmetry.Forward
