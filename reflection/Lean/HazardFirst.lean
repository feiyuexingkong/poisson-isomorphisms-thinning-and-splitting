module

public import HazardSurvival
public import Mathlib.MeasureTheory.Measure.Sub

@[expose] public section

/-!
# First successes on positive gaps

The probability and support arguments apply to any nonzero success
submeasure. The Laplace argument then specializes to delayed survival.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

variable {A B J : Measure ℝ} {r d z : ℝ}

lemma positive_first [SFinite B] (ha : ∀ᵐ x ∂A, 0 < x)
    (hb : ∀ᵐ x ∂B, 0 < x) : ∀ᵐ x ∂firstLaw A B, 0 < x := by
  apply Measure.ae_sum_iff.mpr
  intro n
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [terms,Measure.conv,ae_map_iff (by fun_prop) measurableSet_Ioi,
      Measure.ae_prod_iff_ae_ae (p := fun x : ℝ × ℝ => 0 < x.1 + x.2)
        (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))]
    exact ih.mono fun _ hx => hb.mono fun _ hy => add_pos hx hy

lemma split [IsFiniteMeasure J] (h : A ≤ J) : A + (J - A) = J := by
  have := isFiniteMeasure_of_le J h
  exact (add_comm _ _).trans (Measure.sub_add_cancel_of_le h)

lemma positive_split (hj : ∀ᵐ x ∂J, 0 < x) (h : A ≤ J) [IsFiniteMeasure J] :
    ∀ᵐ x ∂firstLaw A (J-A), 0 < x := by
  have := isFiniteMeasure_of_le J (Measure.sub_le (ν := A))
  exact positive_first (ae_mono h hj) (ae_mono Measure.sub_le hj)

variable [IsProbabilityMeasure J]

lemma probability_split (h : A ≤ J) (ne : A ≠ 0) :
    IsProbabilityMeasure (firstLaw A (J-A)) := by
  have := isFiniteMeasure_of_le J h
  have := isFiniteMeasure_of_le J (Measure.sub_le (ν := A))
  have ha : 0 < (A univ).toReal :=
    ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp ne) (measure_ne_top _ _)
  have e : (A univ).toReal + ((J-A) univ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← add_apply,split h,measure_univ,ENNReal.toReal_one]
  exact probability ha ENNReal.toReal_nonneg e (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

lemma ltVal_split (hj : ∀ᵐ x ∂J, 0 < x) (ha : A ≤ J) (hz : 0 < z) :
    (ltVal z A).toReal + (ltVal z (J-A)).toReal = (ltVal z J).toReal := by
  have := isFiniteMeasure_of_le J ha
  have := isFiniteMeasure_of_le J (Measure.sub_le (ν := A))
  have u := ne_top_of_le_ne_top (measure_ne_top _ _) (ltVal_le_mass (ae_mono ha hj) hz)
  have v := ne_top_of_le_ne_top (measure_ne_top (J-A) _)
    (ltVal_le_mass (ae_mono Measure.sub_le hj) hz)
  rw [← ENNReal.toReal_add u v]
  unfold ltVal
  rw [← lintegral_add_measure,split ha]

theorem first_transform (hj : ∀ᵐ x ∂J, 0 < x) (ha : A ≤ J) (hz : 0 < z) :
    ltVal z (firstLaw A (J-A)) =
      ENNReal.ofReal (firstHit (ltVal z A).toReal
        ((ltVal z J).toReal - (ltVal z A).toReal)) := by
  have := isFiniteMeasure_of_le J ha
  have := isFiniteMeasure_of_le J (Measure.sub_le (ν := A))
  have u := ne_top_of_le_ne_top (measure_ne_top _ _) (ltVal_le_mass (ae_mono ha hj) hz)
  have v := ne_top_of_le_ne_top (measure_ne_top (J-A) _)
    (ltVal_le_mass (ae_mono Measure.sub_le hj) hz)
  have e := ltVal_split hj ha hz
  have b : (ltVal z (J-A)).toReal < 1 := by
    linarith only [e,real_lt hj hz,ENNReal.toReal_nonneg (a := ltVal z A)]
  rw [← e,add_sub_cancel_left]
  exact (law_values ENNReal.toReal_nonneg ENNReal.toReal_nonneg b
    (ENNReal.ofReal_toReal u).symm (ENNReal.ofReal_toReal v).symm).1

theorem success_transform (hj : ∀ᵐ x ∂J, 0 < x) (hr : 0 < r) (hz : 0 < z) (d : ℝ) :
    ltVal z (success J d r) = ENNReal.ofReal
      ((r * Real.exp (-z*d)) * ((1 - (ltVal z J).toReal) / z)) := by
  rw [ltVal,success,lintegral_withDensity_eq_lintegral_mul _ (rate_measurable J d r) (test_meas z),
    ← lintegral_add_right_eq_self (rate J d r * test z) d,
    ENNReal.ofReal_mul (by positivity : 0 ≤ r * Real.exp (-z*d)),← survival_transform hj hz,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  refine Eventually.of_forall fun t => ?_
  by_cases ht : 0 < t
  · have p : d < t+d := by linarith
    dsimp only
    rw [Pi.mul_apply,rate,ite_eq_left p,add_sub_cancel_right,ite_eq_left ht,
      ENNReal.ofReal_mul hr.le,ENNReal.ofReal_mul hr.le,test_add,
      survival,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    change _ = ENNReal.ofReal r * test z d * _
    ac_rfl
  · simp [rate,ht,show ¬ d < t+d by linarith]

theorem success_ne (hj : ∀ᵐ x ∂J, 0 < x) (hr : 0 < r) (d : ℝ) :
    success J d r ≠ 0 := by
  have p : 0 < 1 - (ltVal 1 J).toReal := sub_pos.mpr (real_lt hj zero_lt_one)
  have h : 0 < ltVal 1 (success J d r) := by
    rw [success_transform hj hr zero_lt_one d,ENNReal.ofReal_pos]
    positivity
  intro e
  simp [e,ltVal] at h

end RenewalSymmetry.Hazard
