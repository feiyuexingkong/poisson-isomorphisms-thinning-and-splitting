module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.Probability.Kernel.MeasurableLIntegral

-- Source: 同一映射的泊松同构/Lean/UniformReal.lean. Only local import names changed.
@[expose] public section

/-!
# Inverse transform sampling without losing the random seed

For a probability measure without atoms on the line, the distribution
function inverts the quantile map at every seed in the open interval.
-/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped ENNReal Topology

noncomputable section
namespace UniversalPoisson
namespace Codes

def unitLaw : Measure ℝ := volume.restrict (Ioo 0 1)
instance : IsProbabilityMeasure unitLaw := by
  constructor
  rw [unitLaw,Measure.restrict_apply_univ,Real.volume_Ioo]
  simp

instance : NullSingletonClass unitLaw := by unfold unitLaw; infer_instance

theorem unit_seed : ∀ᵐ u ∂unitLaw, 0 < u ∧ u < 1 :=
  ae_restrict_mem measurableSet_Ioo

theorem unit_cdf {x : ℝ} (hy : x ≤ 1) :
    unitLaw (Iic x) = ENNReal.ofReal x := by
  have he : Iio x ∩ Ioo 0 1 = Ioo 0 x := by
    ext z
    simp only [mem_inter_iff,mem_Iio,mem_Ioo]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_le hy⟩⟩
  rw [← measure_congr (Iio_ae_eq_Iic (μ := unitLaw)),unitLaw,
    Measure.restrict_apply measurableSet_Iio,he,Real.volume_Ioo,sub_zero]

def cdf (μ : Measure ℝ) (x : ℝ) := μ.real (Iic x)

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem cdf_mono : Monotone (cdf μ) :=
  fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

theorem cdf_bounds (x : ℝ) : 0 ≤ cdf μ x ∧ cdf μ x ≤ 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

theorem cdf_limit {l : Filter ℝ} [l.IsCountablyGenerated] {A : Set ℝ}
    (ma : MeasurableSet A)
    (ha : ∀ᵐ y ∂μ, ∀ᶠ x in l, y ≤ x ↔ y ∈ A) :
    Tendsto (cdf μ) l (𝓝 (μ.real A)) := by
  let F (x : ℝ) := (Iic x).indicator (1 : ℝ → ℝ)
  let f := A.indicator (1 : ℝ → ℝ)
  have h : Tendsto (fun x => ∫ y, F x y ∂μ) l (𝓝 (∫ y, f y ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun x =>
        ((show Measurable (1 : ℝ → ℝ) from measurable_const).indicator (measurableSet_Iic (a:=x))).aestronglyMeasurable
    · exact Eventually.of_forall fun x => Eventually.of_forall fun y => by
        simp only [F,indicator]
        split <;> simp
    · filter_upwards [ha] with y hy
      apply tendsto_const_nhds.congr'
      filter_upwards [hy] with x hx
      by_cases h : y ∈ A
      · rw [show f y = 1 from indicator_of_mem h _,
          show F x y = 1 from indicator_of_mem (show y ∈ Iic x from hx.mpr h) _]
      · rw [show f y = 0 from indicator_of_notMem h _,
          show F x y = 0 from indicator_of_notMem (show y ∉ Iic x from mt hx.mp h) _]
  change Tendsto (fun x => μ.real (Iic x)) l (𝓝 (μ.real A))
  simpa only [F, f, integral_indicator_one ma,integral_indicator_one measurableSet_Iic,
    cdf] using h

theorem cdf_top : Tendsto (cdf μ) atTop (𝓝 1) := by
  have h := cdf_limit μ (l := atTop) MeasurableSet.univ (Eventually.of_forall
    fun y => (eventually_ge_atTop y).mono fun _ he => iff_of_true he (mem_univ _))
  simpa [Measure.real] using h

theorem cdf_bot : Tendsto (cdf μ) atBot (𝓝 0) := by
  have h := cdf_limit μ (l := atBot) MeasurableSet.empty (Eventually.of_forall
    fun y => (eventually_lt_atBot y).mono fun _ he => iff_of_false (not_le.mpr he) (notMem_empty _))
  simpa [Measure.real] using h

theorem cdf_cont [NullSingletonClass μ] : Continuous (cdf μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply cdf_limit μ measurableSet_Iic
  have hn : ∀ᵐ y ∂μ, y ≠ x := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton x
  filter_upwards [hn] with y hy
  rcases hy.lt_or_gt with h|h
  · filter_upwards [lt_mem_nhds h] with z hz using iff_of_true (le_of_lt hz) h.le
  · filter_upwards [gt_mem_nhds h] with z hz using iff_of_false (not_le.mpr hz) (not_le.mpr h)

end Codes
end UniversalPoisson
