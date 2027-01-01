module

public import HazardChain

@[expose] public section

/-! # Exponential tails and positive exponential moments -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

variable {J : Measure ℝ} {a x : ℝ}

/-- Exponential decay in the ordinary probability scale. -/
def ExpTail (J : Measure ℝ) : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ x : ℝ, 0 ≤ x → survival J x ≤ C * Real.exp (-a*x)

lemma exp_strip (ha : 0 < a) (hx : 0 < x) :
    test (-a) x = 1 + ENNReal.ofReal a * ∫⁻ t, strip (-a) t x := by
  have e : (fun t => strip (-a) t x) = (Ioo 0 x).indicator (test (-a)) := by
    funext t
    simp [strip,indicator]
  have m : IntegrableOn (fun t : ℝ => Real.exp (a*t)) (Ioc 0 x) volume :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).integrableOn_Ioc
  have eval : (∫ t in (0:ℝ)..x, Real.exp (a*t)) = a⁻¹ * (Real.exp (a*x)-1) := by
    rw [intervalIntegral.integral_comp_mul_left Real.exp ha.ne',
      integral_exp,mul_zero,Real.exp_zero,smul_eq_mul]
  rw [intervalIntegral.integral_of_le hx.le] at eval
  rw [e,lintegral_indicator measurableSet_Ioo,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  simp only [test,neg_neg]
  rw [← ofReal_integral_eq_lintegral_ofReal m (Eventually.of_forall fun _ => (Real.exp_pos _).le),
    eval,← ENNReal.ofReal_mul ha.le,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul,
    ENNReal.ofReal_sub _ zero_le_one,ENNReal.ofReal_one,add_comm,
    tsub_add_cancel_of_le]
  simpa only [ENNReal.ofReal_one] using
    ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (mul_pos ha hx).le)

lemma moment_tail_formula [IsProbabilityMeasure J] (p : ∀ᵐ x ∂J, 0 < x) (ha : 0 < a) :
    ltVal (-a) J = 1 + ENNReal.ofReal a *
      ∫⁻ t : ℝ, if 0 < t then test (-a) t * J (Ioi t) else 0 := by
  calc
    _ = ∫⁻ x, 1 + ENNReal.ofReal a * (∫⁻ t, strip (-a) t x ∂volume) ∂J :=
      lintegral_congr_ae (p.mono fun _ hx => exp_strip ha hx)
    _ = 1 + ENNReal.ofReal a * (∫⁻ t, ∫⁻ x, strip (-a) t x ∂J) := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_lintegral_swap (strip_measurable _).aemeasurable]
    _ = _ := by simp_rw [strip_tail]

theorem ExpTail.moment [IsProbabilityMeasure J] (h : ExpTail J)
    (p : ∀ᵐ x ∂J, 0 < x) : HasExpMoment J := by
  obtain ⟨a,C,ha,hC,b⟩ := h
  let r := a/2
  have hr : 0 < r := by unfold r;positivity
  have f := envelope_finite hr 0
  have e : (∫⁻ t, ENNReal.ofReal (profile r 0 t)) ≠ ∞ := by
    have m := measure_ne_top (envelope r 0) univ
    rwa [(envelope_pdf hr le_rfl).law,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at m
  refine ⟨r,hr,?_⟩
  rw [moment_tail_formula p hr]
  apply ENNReal.add_ne_top.mpr
  refine ⟨ENNReal.one_ne_top,ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_⟩
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) e)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  dsimp only
  by_cases ht : 0 < t
  · have hb := ENNReal.ofReal_le_ofReal (b t ht.le)
    rw [survival,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hb
    rw [ite_eq_left ht,test,neg_neg,profile,ite_eq_left ht.le]
    apply le_trans (mul_le_mul_of_nonneg_left hb bot_le)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul hC.le,
      mul_left_comm,← Real.exp_add,show r*t + -a*t = -r*t by unfold r; ring]
  · rw [ite_eq_right ht]
    exact bot_le

theorem HasExpMoment.tail [IsFiniteMeasure J] (h : HasExpMoment J) : ExpTail J := by
  obtain ⟨a,ha,m⟩ := h
  have u : 0 ≤ (ltVal (-a) J).toReal := ENNReal.toReal_nonneg
  refine ⟨a,(ltVal (-a) J).toReal + 1,ha,by positivity,fun t _ => ?_⟩
  have s : ENNReal.ofReal (Real.exp (a*t)) * J (Ioi t) ≤ ltVal (-a) J := by
    rw [← setLIntegral_const]
    refine le_trans ?_ (setLIntegral_le_lintegral (Ioi t) (test (-a)))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [test,neg_neg]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (mem_Ioi.mp hx).le ha.le))
  have z := ENNReal.toReal_mono m s
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at z
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact z.trans (le_add_of_nonneg_right zero_le_one)

theorem exp_tail_iff [IsProbabilityMeasure J] (p : ∀ᵐ t ∂J, 0 < t) :
    ExpTail J ↔ HasExpMoment J := ⟨fun h => h.moment p,HasExpMoment.tail⟩

theorem renewal_chain_of_tail (F : Measure ℝ) [IsProbabilityMeasure F]
    (p : ∀ᵐ t ∂F, 0 < t) (ac : F ≪ volume) (tail : ExpTail F) (ha : 0 < a) :
    ∃ D U V : Measure ℝ, D ≤ F ∧ D ≠ 0 ∧ Reaches (Arrows.gapLaw F D) U ∧ Reaches U V ∧
      Reaches (exponential a) V ∧ GapData (Arrows.gapLaw F D) ∧ GapData U ∧ GapData V ∧
      GapData (exponential a) :=
  renewal_chain F p ac (tail.moment p) ha

end RenewalSymmetry.Hazard
