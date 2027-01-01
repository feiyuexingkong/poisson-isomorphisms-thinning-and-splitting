module

public import VolumePack

@[expose] public section

/-!
# A coding-radius estimate in terms of ball volume
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}

variable {S : Scene η} {T : Type*} [MeasurableSpace T] {μ : Measure T}

structure VolumeTail (S : Scene η) (μ : Measure T) (D : T → ℝ) : Prop where
  meas : Measurable D
  nonneg : ∀ x, 0 ≤ D x
  bound : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u →
    μ.real {x | u < D x} ≤ C * Real.exp (-c * S.vol (c*u))

theorem tail_of_large [IsProbabilityMeasure μ] [ProperSpace E] [IsFiniteMeasureOnCompacts η]
    {D : T → ℝ} (md : Measurable D) (nn : ∀ x, 0 ≤ D x)
    {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 < M)
    (u₀ : ℝ) (h : ∀ u ≥ u₀, μ.real {x | u < D x} ≤ M * Real.exp (-a * S.vol (b*u))) :
    VolumeTail S μ D := by
  let c := min a b
  have hc : 0 < c := lt_min ha hb
  have ca : c ≤ a := min_le_left _ _
  have cb : c ≤ b := min_le_right _ _
  let C := max M (Real.exp (c * S.vol (c*u₀)))
  have hC : M ≤ C := le_max_left _ _
  refine ⟨md,nn,c,hc,C,hM.trans_le hC,?_⟩
  intro u hu
  rcases le_total u₀ u with h0|h0
  · refine (h u h0).trans (mul_le_mul hC ?_ (Real.exp_pos _).le (hM.le.trans hC))
    rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    exact mul_le_mul ca (S.vol_mono (mul_le_mul_of_nonneg_right cb hu)) (S.vol_nonneg _) ha.le
  refine measureReal_le_one.trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
  rw [← Real.exp_add,Real.one_le_exp_iff,neg_mul]
  linarith [mul_le_mul_of_nonneg_left (S.vol_mono (mul_le_mul_of_nonneg_left h0 hc.le)) hc.le]

end Homogeneous
