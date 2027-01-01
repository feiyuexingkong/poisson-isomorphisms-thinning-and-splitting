module

public import TwoArrows
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace RenewalSymmetry

namespace Laplace
abbrev UnitSeg := Icc (0:ℝ) 1

lemma compact_integral_cont (P : Measure UnitSeg) [IsFiniteMeasure P] :
    Continuous fun f : C(UnitSeg, ℝ) => ∫ x, f x ∂P := by
  have c := (continuous_integral (μ := P) (G := ℝ)).comp
    (ContinuousMap.toLp (E := ℝ) 1 P ℝ).continuous
  exact c.congr (fun f => integral_congr_ae (ContinuousMap.coeFn_toLp P f))

lemma moment_ext {P Q : Measure UnitSeg} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ n : ℕ, (∫ x, (x:ℝ)^n ∂P) = ∫ x, (x:ℝ)^n ∂Q) : P = Q := by
  have pi (μ : Measure UnitSeg) [IsFiniteMeasure μ] (p : Polynomial ℝ) :
      Integrable (fun x : UnitSeg => p.eval (x:ℝ)) μ :=
    (p.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (p : Polynomial ℝ) : (∫ x : UnitSeg, p.eval (x:ℝ) ∂P) =
      ∫ x : UnitSeg, p.eval (x:ℝ) ∂Q := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp_rw [Polynomial.eval_add]
      rw [integral_add (pi P p) (pi P q), integral_add (pi Q p) (pi Q q), hp, hq]
    | monomial n a =>
      simp_rw [Polynomial.eval_monomial, integral_const_mul, h n]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have cl := isClosed_eq (compact_integral_cont P) (compact_integral_cont Q)
  refine closure_minimal (s := (↑(polynomialFunctions (Icc (0:ℝ) 1)) : Set C(UnitSeg,ℝ)))
    ?_ cl (show f.toContinuousMap ∈ _ from
      continuousMap_mem_polynomialFunctions_closure 0 1 f.toContinuousMap)
  rintro g ⟨p, _, rfl⟩
  exact he p

def compactify (x : ℝ) : UnitSeg :=
  ⟨Real.exp (-max 0 x), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))⟩

lemma compactify_meas : Measurable compactify :=
  Measurable.subtype_mk (by fun_prop)

variable {μ : Measure ℝ}

lemma undo_compact (hμ : ∀ᵐ x ∂μ, 0 < x) :
    (μ.map compactify).map (fun x => -Real.log x.val) = μ := by
  rw [Measure.map_map (show Measurable (fun x : UnitSeg => -Real.log x.val) by fun_prop) compactify_meas]
  conv => rhs; rw [← Measure.map_id (μ := μ)]
  apply Measure.map_congr
  filter_upwards [hμ] with x hx
  simp [compactify, max_eq_right hx.le]

lemma compact_moment (hμ : ∀ᵐ x ∂μ, 0 < x) (n : ℕ) :
    (∫ y, (y:ℝ)^n ∂μ.map compactify) = (ltVal n μ).toReal := by
  rw [integral_map compactify_meas.aemeasurable (by fun_prop)]
  have eq : (fun x => (compactify x).val ^ n) =ᵐ[μ] fun x => Real.exp (-(n:ℝ)*x) := by
    filter_upwards [hμ] with x hx
    simp [compactify, max_eq_right hx.le, ← Real.exp_natCast_mul]
  rw [integral_congr_ae eq, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun x => (Real.exp_pos _).le)) (by fun_prop)]
  rfl

lemma right_zero [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, 0 < x) :
    Tendsto (fun z => (ltVal z μ).toReal) (𝓝[>] (0:ℝ)) (𝓝 (ltVal 0 μ).toReal) := by
  have eq (z : ℝ) : (ltVal z μ).toReal = ∫ x, Real.exp (-z*x) ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun x =>
      (Real.exp_pos _).le)) (by fun_prop)]
    rfl
  simp_rw [eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall (fun _ => by fun_prop)) ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    filter_upwards [hμ] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (le_of_lt (mem_Ioi.mp hz))) hx.le)
  · exact Eventually.of_forall fun x =>
      (show Continuous (fun z : ℝ => Real.exp (-z*x)) by fun_prop).continuousWithinAt

end Laplace

open Laplace in
/-- Uniqueness on positive gaps using only positive arguments of the transform. -/
theorem ltVal_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x)
    (h : ∀ z : ℝ, 0 < z → ltVal z μ = ltVal z ν) : μ = ν := by
  have he : μ.map compactify = ν.map compactify := by
    apply moment_ext
    intro n
    rw [compact_moment hμ, compact_moment hν]
    cases n with
    | zero =>
      simp only [Nat.cast_zero]
      apply tendsto_nhds_unique (right_zero hμ)
      apply (right_zero hν).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [h z hz]
    | succ n => rw [h _ (by positivity)]
  rw [← undo_compact hμ, ← undo_compact hν, he]

end RenewalSymmetry
