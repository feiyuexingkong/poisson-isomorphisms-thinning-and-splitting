module

public import LayerLaw
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Counts at the two ends of the intensity range
-/

open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson

theorem small_mean {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ x : ℝ≥0, 0 < x ∧ poissonMeasure x ({0} : Set ℕ)ᶜ < δ := by
  have h : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => 1 - Real.exp (-x)) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hz := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at hz
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,he⟩ := (hp.and (hz.eventually (gt_mem_nhds hδ))).exists
  refine ⟨x.toNNReal,Real.toNNReal_pos.mpr hx,?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change ENNReal.ofReal ((poissonMeasure x.toNNReal).real ({0} : Set ℕ)ᶜ) < δ
  rw [probReal_compl_eq_one_sub (measurableSet_singleton _),
      poissonMeasure_real_singleton,Real.coe_toNNReal x hx.le]
  simpa using he

theorem large_mean {δ : ℝ≥0∞} (hδ : 0 < δ) (m : ℕ) :
    ∃ x : ℝ≥0, 0 < x ∧ poissonMeasure x (Iic m) < δ := by
  let f : ℕ → ℝ → ℝ≥0∞ := fun i x =>
    ENNReal.ofReal (Real.exp (-x) * x^i / i.factorial)
  have h (i : ℕ) : Tendsto (f i) atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).div_const
      (i.factorial:ℝ)
    simpa only [f,mul_comm,zero_div,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  have hz := tendsto_finsetSum (f := f) (a := fun _ => 0) (Finset.range (m+1))
    (fun i _ => h i)
  rw [Finset.sum_const_zero] at hz
  obtain ⟨x,hx,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hz.eventually (gt_mem_nhds hδ))).exists
  refine ⟨x.toNNReal,Real.toNNReal_pos.mpr hx,?_⟩
  have hu : Iic m ⊆ ⋃ i ∈ Finset.range (m+1), ({i} : Set ℕ) := by
    intro i hi
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩⟩
  apply lt_of_le_of_lt (measure_mono hu)
  apply lt_of_le_of_lt (measure_biUnion_finset_le _ _)
  simp only [poissonMeasure_singleton,Real.coe_toNNReal x hx.le]
  exact he

end UniversalPoisson
