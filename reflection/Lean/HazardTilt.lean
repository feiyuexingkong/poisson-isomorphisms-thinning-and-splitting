module

public import HazardSeed
public import Mathlib.MeasureTheory.Measure.Interval

@[expose] public section

/-! # The normalized tilt and the strict gain under a second tilt -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RenewalSymmetry.Hazard

def tiltLaw (B : Measure ℝ) (a : ℝ) := B.withDensity (test (-a))

variable {A B : Measure ℝ} {u v a c : ℝ}

lemma tilt_mass (B : Measure ℝ) (a : ℝ) : tiltLaw B a univ = ltVal (-a) B := by
  rw [tiltLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rfl

lemma tilt_twice (B : Measure ℝ) (a : ℝ) : tiltLaw B (a+a) = tiltLaw (tiltLaw B a) a := by
  rw [tiltLaw,tiltLaw,tiltLaw,← withDensity_mul _ (test_meas _) (test_meas _)]
  congr 1
  funext x
  rw [Pi.mul_apply,test,test,neg_neg,neg_neg,add_mul,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma Seed.tilt_probability (h : Seed A B u v a c) :
    IsProbabilityMeasure (tiltLaw B a) := ⟨(tilt_mass _ _).trans h.normalize⟩

lemma Seed.double_finite (h : Seed A B u v a c) : IsFiniteMeasure (tiltLaw B (a+a)) :=
  isFiniteMeasure_withDensity h.higher

lemma Seed.tilt_tail (h : Seed A B u v a c) :
    0 < (tiltLaw B a).real (Ioi v) := by
  have := h.tilt_probability
  have ac : B ≪ tiltLaw B a := withDensity_absolutelyContinuous' (test_meas _).aemeasurable
    (Eventually.of_forall fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  exact ENNReal.toReal_pos (mt (fun e => ac e) h.tail) (measure_ne_top _ _)

lemma Seed.gain (h : Seed A B u v a c) :
    1 < (tiltLaw B (a+a)).real univ := by
  have := h.tilt_probability
  have := h.double_finite
  have p : ∀ᵐ x ∂tiltLaw B a, 0 < x :=
    (withDensity_absolutelyContinuous B _).ae_le h.support
  have s := tilt_strict p (IsProbabilityMeasure.ne_zero _) h.tilt
  rw [← tilt_mass,← tilt_twice,measure_univ (μ := tiltLaw B a)] at s
  simpa [Measure.real] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top
    (measure_ne_top _ _)).mpr s

lemma tilt_interval {s : Set ℝ} [IsFiniteMeasure (tiltLaw B a)] (hs : MeasurableSet s) :
    (tiltLaw B a).real s = ∫ t in s, Real.exp (a*t) ∂B := by
  have m : Measurable (fun t => Real.exp (a*t)) := by fun_prop
  have n : 0 ≤ᵐ[B.restrict s] (fun t => Real.exp (a*t)) :=
    Eventually.of_forall fun _ => (Real.exp_pos _).le
  have f := measure_ne_top (tiltLaw B a) s
  simp only [tiltLaw,withDensity_apply _ hs,test,neg_neg] at f
  have i := (lintegral_ofReal_ne_top_iff_integrable m.aestronglyMeasurable n).mp f
  rw [Measure.real,tiltLaw,withDensity_apply _ hs]
  simp only [test,neg_neg]
  rw [← ofReal_integral_eq_lintegral_ofReal i n,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae n)]

lemma double_tail [IsFiniteMeasure (tiltLaw B a)] [IsFiniteMeasure (tiltLaw B (a+a))]
    (ha : 0 < a) (x : ℝ) :
    Real.exp (a*x) * (tiltLaw B a).real (Ioi x) ≤ (tiltLaw B (a+a)).real (Ioi x) := by
  have m : ENNReal.ofReal (Real.exp (a*x)) * tiltLaw B a (Ioi x) ≤ tiltLaw B (a+a) (Ioi x) := by
    rw [tilt_twice]
    change _ ≤ ((tiltLaw B a).withDensity (test (-a))) (Ioi x)
    rw [withDensity_apply _ measurableSet_Ioi,
      ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [test,neg_neg]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (mem_Ioi.mp ht).le ha.le))
  have q := ENNReal.toReal_mono (measure_ne_top _ _) m
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at q

lemma Seed.eventual_surplus (h : Seed A B u v a c) (w : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : ℝ, L < x →
      1 + Real.exp (a*w) * (tiltLaw B (a+a)).real (Ioi x) ≤ (tiltLaw B (a+a)).real (Iic x) := by
  have := h.double_finite
  let R := tiltLaw B (a+a)
  have m : Tendsto (fun x => R.real (Iic x)) atTop (𝓝 (R.real univ)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top R univ)).tendsto.comp
      (tendsto_measure_Iic_atTop R)
  have t : Tendsto (fun x => R.real (Ioi x)) atTop (𝓝 0) := by
    simpa only [← compl_Iic,measureReal_compl measurableSet_Iic,sub_self] using
      ((tendsto_const_nhds (x := R.real univ)).sub m)
  have q : Tendsto (fun x => 1 + Real.exp (a*w) * R.real (Ioi x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (t.const_mul (Real.exp (a*w)))
  obtain ⟨y,hy⟩ := eventually_atTop.1 (q.eventually_lt m h.gain)
  exact ⟨max 1 y,zero_lt_one.trans_le (le_max_left _ _),
    fun x hx => (hy x ((le_max_right _ _).trans hx.le)).le⟩

end RenewalSymmetry.Hazard
