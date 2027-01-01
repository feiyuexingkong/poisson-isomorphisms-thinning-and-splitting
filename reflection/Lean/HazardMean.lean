module

public import HazardStep

@[expose] public section

/-! # Finite mean and normalization for exponential laws -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

variable {J : Measure ℝ} {a : ℝ}

theorem HasExpMoment.finite_mean (h : HasExpMoment J) :
    (∫⁻ t, ENNReal.ofReal t ∂J) ≠ ∞ := by
  obtain ⟨b,hb,m⟩ := h
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := b⁻¹)) m)
  rw [ltVal,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  change ENNReal.ofReal t ≤ ENNReal.ofReal b⁻¹ * test (-b) t
  rw [test,neg_neg,← ENNReal.ofReal_mul (inv_pos.mpr hb).le]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_inv_mul,le_div_iff₀ hb,mul_comm]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

lemma exponential_tilt (ha : 0 < a) : ltVal (-a) (exponential (a+a)) = 2 := by
  have := exponential_probability ha
  have z : (fun x => ENNReal.ofReal (exponentialDensity (a+a) x)) * test (-a) =
      fun x => 2 * ENNReal.ofReal (exponentialDensity a x) := by
    funext x
    rw [Pi.mul_apply,test,neg_neg,exponentialDensity,exponentialDensity]
    by_cases e : 0 ≤ x
    · rw [ite_eq_left e,ite_eq_left e,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (a+a)*Real.exp (-(a+a)*x)),
        mul_assoc,← Real.exp_add,show -(a+a)*x+a*x = -a*x by ring,← two_mul,mul_assoc,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    · simp [e]
  have i : (∫⁻ x, ENNReal.ofReal (exponentialDensity a x)) = 1 := by
    have u := measure_univ (μ := exponential a)
    rwa [exponential,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at u
  rw [ltVal,exponential,lintegral_withDensity_eq_lintegral_mul _
    (exponential_pdf (add_pos ha ha)).measurable.ennreal_ofReal (test_meas _),z,
    lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞),i,mul_one]

theorem exponential_moment (ha : 0 < a) : HasExpMoment (exponential a) := by
  have b : 0 < a/2 := by positivity
  refine ⟨a/2,b,?_⟩
  have e := exponential_tilt b
  rw [add_halves] at e
  rw [e]
  norm_num

structure GapData (J : Measure ℝ) : Prop where
  probability : IsProbabilityMeasure J
  support : ∀ᵐ t ∂J, 0 < t
  ac : J ≪ volume
  moment : HasExpMoment J

theorem GapData.finite_mean (f : GapData J) :
    (∫⁻ t, ENNReal.ofReal t ∂J) ≠ ∞ := f.moment.finite_mean

theorem exponential_data (ha : 0 < a) : GapData (exponential a) :=
  ⟨exponential_probability ha,exponential_positive ha,(exponential_pdf ha).ac,exponential_moment ha⟩

end RenewalSymmetry.Hazard
