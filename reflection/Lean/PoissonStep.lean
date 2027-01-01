module

public import PoissonFuture

@[expose] public section

/-! # Verifying the renewal equation for an exponential first waiting time -/
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section
namespace RenewalSymmetry.Poisson

open Hazard


variable {g : ℝ → ℝ} {a T : ℝ}

lemma bounded_meas_integrable {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {f : E → ℝ} (mf : Measurable f) (hf : ∀ x, f x ∈ Icc 0 1) :
    Integrable f μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' mf.aestronglyMeasurable
  exact Eventually.of_forall fun t => by simpa [abs_of_nonneg (hf t).1] using (hf t).2

lemma bounded_mul {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    x*y ∈ Icc 0 1 := ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

/-- Split the first exponential waiting time at the fixed horizon. -/
lemma at_horizon (ha : 0 < a) (hT : 0 ≤ T) (mg : Measurable g)
    (hg : ∀ t, g t ∈ Icc 0 1) (tail : ∀ t, T < t → g t = 1) :
    (∫ x, g x ∂exponential a) =
      (∫ x in (0:ℝ)..T, a * Real.exp (-a*x) * g x) + Real.exp (-a*T) := by
  let := exponential_probability ha
  rw [← integral_add_compl (measurableSet_Iic (a := T)) (bounded_meas_integrable mg hg),
    compl_Iic]
  congr 1
  · have eq : Iic T =ᵐ[exponential a] Ioc 0 T := by
      filter_upwards [exponential_positive ha] with x hx
      exact ⟨fun h => ⟨hx,h⟩,fun h => h.2⟩
    have md : Measurable (fun x => ENNReal.ofReal (exponentialDensity a x)) := by
      apply Measurable.ennreal_ofReal
      exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
    rw [setIntegral_congr_set eq,exponential,
      setIntegral_withDensity_eq_setIntegral_toReal_smul md
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g measurableSet_Ioc,
      intervalIntegral.integral_of_le hT]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    change (ENNReal.ofReal (exponentialDensity a x)).toReal • g x = a * Real.exp (-a*x) * g x
    rw [exponentialDensity,ite_eq_left hx.1.le,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi
    (show EqOn g (fun _ => (1:ℝ)) (Ioi T) from fun x hx => tail x hx),
    setIntegral_const,smul_eq_mul,mul_one]
  exact exponential_survival ha hT

theorem renewal_step (ha : 0 < a) (hT : 0 ≤ T) (mg : Measurable g)
    (hg : ∀ t, g t ∈ Icc 0 1) (tail : ∀ t, T < t → g t = 1)
    {u : ℝ} (hu : 0 ≤ u) :
    (∫ x, g (u+x) * future a T g (u+x) ∂exponential a) = future a T g u := by
  let q := fun x => g (u+x) * future a T g (u+x)
  have mq : Measurable q := (mg.mul (future_meas ha mg hg T)).comp
    (measurable_const.add measurable_id)
  have hq : ∀ t, q t ∈ Icc 0 1 := fun _ => bounded_mul (hg _) (future_bounds ha hg tail _)
  have tq : ∀ t, T < t → q t = 1 := by
    intro t ht
    have e : T < u+t := ht.trans_le (le_add_of_nonneg_left hu)
    unfold q
    rw [tail _ e,future_tail tail e.le a,one_mul]
  change (∫ x, q x ∂exponential a) = _
  rw [at_horizon ha hT mq hq tq]
  have w : (fun x => a * Real.exp (-a*x) * q x) =
      (fun x => future a T g u * (a*g (u+x) *
        Real.exp (-a * ∫ t in (0:ℝ)..x, g (u+t)))) := by
    funext x
    unfold q
    calc
      _ = a * g (u+x) * (Real.exp (-a*x) * future a T g (u+x)) := by ring
      _ = _ := by rw [future_shift mg hg];ring
  have d := future_shift mg hg a T u T
  rw [future_tail tail (le_add_of_nonneg_left hu) a,mul_one] at d
  have m : Measurable (fun x => g (u+x)) := mg.comp (measurable_const.add measurable_id)
  rw [w,intervalIntegral.integral_const_mul,
    integral_primitive m (fun x => hg (u+x)) hT a,d]
  ring

end RenewalSymmetry.Poisson
