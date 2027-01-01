module

public import Reweighted
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# A dominated success measure from almost everywhere hazard bounds

The finite increment estimate uses the upper bound only inside a Lebesgue
integral. Iterating it on equal subintervals gives the exact exponential
factor without any smoothness assumption on the density.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RenewalSymmetry.Hazard

def survival (J : Measure ℝ) (t : ℝ) : ℝ := J.real (Ioi t)

structure Bounds (J : Measure ℝ) (f : ℝ → ℝ) (K c d : ℝ) : Prop where
  positive : ∀ᵐ x ∂J, 0 < x
  density : J = volume.withDensity (fun x => ENNReal.ofReal (f x))
  measurable : Measurable f
  nonneg : ∀ᵐ x ∂volume, 0 ≤ f x
  upper : ∀ᵐ x ∂volume, 0 ≤ x → f x ≤ K * survival J x
  lower : ∀ᵐ x ∂volume, d < x → c * survival J x ≤ f x

def rate (J : Measure ℝ) (d r t : ℝ) : ℝ≥0∞ :=
  if d < t then ENNReal.ofReal (r * survival J (t-d)) else 0

def success (J : Measure ℝ) (d r : ℝ) : Measure ℝ :=
  volume.withDensity (rate J d r)

variable {J : Measure ℝ} {f : ℝ → ℝ} {K c d r : ℝ}

lemma survival_nonneg (J : Measure ℝ) (t : ℝ) : 0 ≤ survival J t :=
  measureReal_nonneg

variable [IsFiniteMeasure J]

lemma survival_antitone (J : Measure ℝ) [IsFiniteMeasure J] : Antitone (survival J) :=
  fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)

lemma rate_measurable (J : Measure ℝ) [IsFiniteMeasure J] (d r : ℝ) :
    Measurable (rate J d r) := by
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id) _ measurable_const
  exact (measurable_const.mul ((survival_antitone J).measurable.comp
    (measurable_id.sub measurable_const))).ennreal_ofReal

lemma Bounds.increment (p : Bounds J f K c d) (hK : 0 < K)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    (1 - K*h) * survival J a ≤ survival J (a+h) := by
  have bound : J (Ioc a (a+h)) ≤ ENNReal.ofReal (K * survival J a * h) := by
    calc
      _ = ∫⁻ t in Ioc a (a+h), ENNReal.ofReal (f t) := by
        rw [p.density, withDensity_apply _ measurableSet_Ioc]
      _ ≤ ∫⁻ _t in Ioc a (a+h), ENNReal.ofReal (K * survival J a) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae p.upper, ae_restrict_mem measurableSet_Ioc] with t ht mt
        exact ENNReal.ofReal_le_ofReal ((ht (ha.trans mt.1.le)).trans
          (mul_le_mul_of_nonneg_left (survival_antitone J mt.1.le) hK.le))
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left,
          ENNReal.ofReal_mul (mul_nonneg hK.le (survival_nonneg _ _))]
  have b : J.real (Ioc a (a+h)) ≤ K * survival J a * h := by
    have q := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
    rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hK.le (survival_nonneg _ _)) hh)] at q
  have decomp : survival J a = J.real (Ioc a (a+h)) + survival J (a+h) := by
    unfold survival
    rw [← measureReal_union Ioc_disjoint_Ioi_same measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi
      (le_add_of_nonneg_right hh)]
  linarith only [b,decomp]

lemma Bounds.iterate (p : Bounds J f K c d) (hK : 0 < K)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (small : K*h ≤ 1) (n : ℕ) :
    (1 - K*h)^n * survival J a ≤ survival J (a + n*h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr small)).trans
      (p.increment hK (by positivity) hh)

theorem Bounds.compare (p : Bounds J f K c d) (hK : 0 < K)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    Real.exp (-(K*h)) * survival J a ≤ survival J (a+h) := by
  apply le_of_tendsto ((Real.tendsto_one_add_div_pow_exp (-(K*h))).mul_const (survival J a))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (K*h))]
    with n hn
  have hn' : (0:ℝ) < n := (mul_nonneg hK.le hh).trans_lt hn
  have sm : K * (h/n) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hn']
    exact hn.le
  have u := p.iterate hK ha (div_nonneg hh hn'.le) sm n
  rw [mul_div_cancel₀ h hn'.ne', ← mul_div_assoc, sub_eq_add_neg, ← neg_div] at u
  exact u

theorem Bounds.survival_shift (p : Bounds J f K c d) (hK : 0 < K) (hd : 0 < d)
    {t : ℝ} (ht : d ≤ t) :
    survival J (t-d) ≤ Real.exp (K*d) * survival J t := by
  have u := p.compare hK (sub_nonneg.mpr ht) hd.le
  rw [sub_add_cancel,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at u
  exact u

theorem Bounds.success_le (p : Bounds J f K c d) (hK : 0 < K) (hd : 0 < d)
    (hr : 0 < r) (small : r < c * Real.exp (-(K*d))) : success J d r ≤ J := by
  calc
    _ ≤ volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
      apply withDensity_mono
      filter_upwards [p.lower] with t ht
      unfold rate
      split
      · rename_i gt
        apply ENNReal.ofReal_le_ofReal
        have s : r * Real.exp (K*d) ≤ c := by
          rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)] at small
          exact small.le
        calc
          _ ≤ r * (Real.exp (K*d) * survival J t) :=
            mul_le_mul_of_nonneg_left (p.survival_shift hK hd gt.le) hr.le
          _ ≤ c * survival J t := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right s (survival_nonneg _ _)
          _ ≤ f t := ht gt
      · exact bot_le
    _ = J := p.density.symm

end RenewalSymmetry.Hazard
