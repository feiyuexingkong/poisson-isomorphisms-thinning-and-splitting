module

public import HazardTruncate
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Bounded densities smooth one another

Approximating one density in L¹ by bounded continuous functions controls
the convolution error uniformly in the output point.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RenewalSymmetry.Hazard

def blend (P : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ y, f (x-y) ∂P

variable {P J : Measure ℝ} {f g : ℝ → ℝ} {C : ℝ}

lemma blend_continuous [IsFiniteMeasure P] (hf : Continuous f) (h : ∀ x, ‖f x‖ ≤ C) :
    Continuous (blend P f) := by
  refine continuous_of_dominated (F := fun x y => f (x-y)) (bound := fun _ => C)
    (fun x => (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun y => h _) (integrable_const _) ?_
  exact Eventually.of_forall fun y => hf.comp (continuous_id.sub continuous_const)

lemma blend_estimate (hC : 0 < C) (u : P ≤ ENNReal.ofReal C • (volume : Measure ℝ))
    (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    dist (blend P f x) (blend P g x) ≤ C * ∫ t, ‖f t - g t‖ := by
  have i : Integrable (fun y => f (x-y)) P :=
    ((hf.comp_sub_left x).smul_measure ENNReal.ofReal_ne_top).mono_measure u
  have j : Integrable (fun y => g (x-y)) P :=
    ((hg.comp_sub_left x).smul_measure ENNReal.ofReal_ne_top).mono_measure u
  have k : Integrable (fun y => ‖f (x-y) - g (x-y)‖) (ENNReal.ofReal C • volume) :=
    ((hf.sub hg).norm.comp_sub_left x).smul_measure ENNReal.ofReal_ne_top
  rw [dist_eq_norm,blend,blend,← integral_sub i j]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_measure u (Eventually.of_forall fun _ => norm_nonneg _) k).trans ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal hC.le,smul_eq_mul,
    integral_sub_left_eq_self (fun t => ‖f t - g t‖) volume x]

theorem blend_smooth [IsFiniteMeasure P] (hC : 0 < C)
    (u : P ≤ ENNReal.ofReal C • (volume : Measure ℝ)) (hf : Integrable f) :
    Continuous (blend P f) := by
  apply Metric.continuous_iff.mpr
  intro x ε he
  obtain ⟨g,b,hg⟩ := hf.exists_boundedContinuous_integral_sub_le
    (show 0 < ε/3/C by positivity)
  have cnt : Continuous (blend P g) := blend_continuous g.continuous g.norm_coe_le_norm
  have close (t : ℝ) : dist (blend P f t) (blend P g t) ≤ ε/3 := by
    refine (blend_estimate hC u hf hg t).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp b
  obtain ⟨δ,hδ,w⟩ := Metric.continuous_iff.mp cnt x (ε/3) (by positivity)
  refine ⟨δ,hδ,fun y hy => ?_⟩
  refine lt_of_le_of_lt (dist_triangle4 _ (blend P g y) (blend P g x) _) ?_
  rw [dist_comm (blend P g x) (blend P f x)]
  linarith only [w y hy,close x,close y]

end RenewalSymmetry.Hazard
