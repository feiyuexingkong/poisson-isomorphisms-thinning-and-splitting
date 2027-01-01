module

public import HazardCommon
public import Mathlib.MeasureTheory.Measure.Interval

@[expose] public section

/-!
# Specialization to an arbitrary exponential rate
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RenewalSymmetry.Hazard

def exponentialDensity (a x : ℝ) : ℝ :=
  if 0 ≤ x then a * Real.exp (-a*x) else 0

def exponential (a : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (exponentialDensity a x))

variable {a d x K c : ℝ}

theorem exponential_cdf (ha : 0 < a) (hx : 0 ≤ x) :
    exponential a (Iic x) = ENNReal.ofReal (1 - Real.exp (-a*x)) := by
  have m : (fun t => ENNReal.ofReal (exponentialDensity a t)) =
      (Ici (0:ℝ)).indicator (fun t => ENNReal.ofReal a * test a t) := by
    funext t
    by_cases h : 0 ≤ t <;> simp [indicator,exponentialDensity,test,h,ENNReal.ofReal_mul ha.le]
  rw [exponential,withDensity_apply _ measurableSet_Iic,m,lintegral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici,Ici_inter_Iic,
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,lintegral_const_mul _ (test_meas _)]
  rcases hx.eq_or_lt with e|h
  · subst x
    simp
  rw [test_interval ha h,← mul_assoc,← ENNReal.ofReal_mul ha.le,mul_inv_cancel₀ ha.ne',
    ENNReal.ofReal_one,one_mul,ENNReal.ofReal_sub _ (Real.exp_pos _).le,ENNReal.ofReal_one]
  rfl

theorem exponential_positive (ha : 0 < a) : ∀ᵐ x ∂exponential a, 0 < x := by
  rw [ae_iff]
  have e : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext; simp
  rw [e,exponential_cdf ha le_rfl]
  simp

theorem exponential_probability (ha : 0 < a) : IsProbabilityMeasure (exponential a) := by
  have u : Tendsto (fun x : ℝ => Real.exp (-a*x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  have v := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).sub u)
  rw [sub_zero, ENNReal.ofReal_one] at v
  refine ⟨tendsto_nhds_unique (tendsto_measure_Iic_atTop _) (v.congr' ?_)⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (exponential_cdf ha ht).symm

theorem exponential_survival (ha : 0 < a) (hx : 0 ≤ x) :
    survival (exponential a) x = Real.exp (-a*x) := by
  have := exponential_probability ha
  have u : Real.exp (-a*x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hx)
  rw [survival,← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,
    Measure.real,exponential_cdf ha hx,ENNReal.toReal_ofReal (sub_nonneg.mpr u)]
  ring

theorem exponential_bounds (ha : 0 < a) (hd : 0 < d) :
    Bounds (exponential a) (exponentialDensity a) a a d := by
  refine ⟨exponential_positive ha,rfl,?_,?_,?_,?_⟩
  · exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
      measurable_const
  · refine Eventually.of_forall fun x => ?_
    unfold exponentialDensity
    split <;> positivity
  · refine Eventually.of_forall fun x hx => ?_
    rw [exponentialDensity,ite_eq_left hx,exponential_survival ha hx]
  · refine Eventually.of_forall fun x hx => ?_
    have hx' := (hd.trans hx).le
    rw [exponentialDensity,ite_eq_left hx',exponential_survival ha hx']

variable {J : Measure ℝ} {f : ℝ → ℝ}

lemma Bounds.weaken {K' c' : ℝ} (h : Bounds J f K c d)
    (u : K ≤ K') (l : c' ≤ c) : Bounds J f K' c' d := by
  refine ⟨h.positive,h.density,h.measurable,h.nonneg,?_,?_⟩
  · filter_upwards [h.upper] with t ht ht'
    exact (ht ht').trans (mul_le_mul_of_nonneg_right u (survival_nonneg J t))
  · filter_upwards [h.lower] with t ht ht'
    exact (mul_le_mul_of_nonneg_right l (survival_nonneg J t)).trans (ht ht')

/-- For any target rate, the two actual first-hit measures coincide.
The witnesses include both decompositions of the original probability laws. -/
theorem to_exponential [IsProbabilityMeasure J] (h : Bounds J f K c d)
    (hK : 0 < K) (hc : 0 < c) (hd : 0 < d) (ha : 0 < a) :
    ∃ V : Measure ℝ, IsProbabilityMeasure V ∧ (∀ᵐ x ∂V, 0 < x) ∧
      Reaches J V ∧ Reaches (exponential a) V := by
  have := exponential_probability ha
  exact common_law (h.weaken (le_max_left K a) (min_le_left c a))
    ((exponential_bounds ha hd).weaken (le_max_right K a) (min_le_right c a))
    (hK.trans_le (le_max_left _ _)) (lt_min hc ha) hd

end RenewalSymmetry.Hazard
