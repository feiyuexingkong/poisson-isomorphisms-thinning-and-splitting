module

public import PoissonBase
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

/-! # An exact integral identity for arbitrary measurable factors in the unit interval -/
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section
namespace RenewalSymmetry.Poisson

open Hazard


variable {g : ℝ → ℝ} {a T : ℝ}

lemma bounded_integral (mg : Measurable g) (hg : ∀ t, g t ∈ Icc 0 1) (u v : ℝ) :
    IntervalIntegrable g volume u v := by
  apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun' mg.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    simp only [Real.norm_eq_abs,abs_of_nonneg (hg t).1]
    exact (hg t).2

/-- An absolutely continuous primitive makes the generating functional valid
for all bounded measurable tests, including discontinuous step functions. -/
lemma integral_primitive (mg : Measurable g) (hg : ∀ t, g t ∈ Icc 0 1)
    (hT : 0 ≤ T) (a : ℝ) :
    (∫ x in (0:ℝ)..T, a*g x * Real.exp (-a * ∫ y in (0:ℝ)..x, g y)) =
      1 - Real.exp (-a * ∫ y in (0:ℝ)..T, g y) := by
  let Q := fun x : ℝ => ∫ y in (0:ℝ)..x, g y
  let f := fun z : ℝ => -Real.exp (-a*z)
  have m := bounded_integral mg hg 0 T
  have mq : MapsTo Q (uIcc 0 T) (Icc 0 T) := by
    rw [uIcc_of_le hT]
    intro x hx
    refine ⟨intervalIntegral.integral_nonneg_of_forall hx.1 (fun y => (hg y).1),?_⟩
    have v := intervalIntegral.integral_mono_on hx.1 (bounded_integral mg hg 0 x)
      (intervalIntegrable_const (c := (1:ℝ))) (fun y _ => (hg y).2)
    simpa [Q] using v.trans (by simpa using hx.2 : (∫ _ in (0:ℝ)..x, (1:ℝ)) ≤ T)
  have cd : ContDiffOn ℝ 1 f (Icc 0 T) := by unfold f;fun_prop
  obtain ⟨K,hK⟩ := cd.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have ac : AbsolutelyContinuousOnInterval (f ∘ Q) 0 T :=
    hK.comp_absolutelyContinuousOnInterval mq
      (m.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  refine Eq.trans (b := ∫ x in (0:ℝ)..T, deriv (f ∘ Q) x) ?_ ?_
  · apply intervalIntegral.integral_congr_ae
    filter_upwards [m.ae_hasDerivAt_integral] with x hx h
    have d : HasDerivAt Q (g x) x := hx (uIoc_subset_uIcc h) 0 (by simp)
    have e := (d.const_mul (-a)).exp.neg
    change a * g x * Real.exp (-a * Q x) =
      deriv (-fun y => Real.exp (-a * Q y)) x
    rw [e.deriv]
    ring
  rw [ac.integral_deriv_eq_sub]
  simp only [Function.comp_apply,f,Q,intervalIntegral.integral_same,mul_zero,Real.exp_zero]
  ring

end RenewalSymmetry.Poisson
