module

public import CommonCounts
public import DensityLimit

@[expose] public section

/-!
# Calibration under marginal Poisson laws

No independence between counts along a branch is assumed. Geometric
growth can always be imposed by selecting a subsequence.
-/
open MeasureTheory Set ProbabilityTheory Filter Function
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Tree

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]

theorem poisson_cdf (m : ℕ) (a : ℝ≥0) :
    Continuous (fun t : ℝ => poissonMeasure (t.toNNReal * a) (Iic m)) := by
  let s := Finset.range (m+1)
  have he : Iic m = ⋃ n ∈ s, {n} := by
    ext i
    simp [s]
  have hd : (s : Set ℕ).PairwiseDisjoint (fun n => ({n} : Set ℕ)) := by
    intro i _ j _ ne
    exact Set.disjoint_singleton.mpr ne
  simp only [he,measure_biUnion_finset hd (fun n _ => measurableSet_singleton n),
    poissonMeasure_singleton,NNReal.coe_mul]
  apply continuous_finsetSum
  intro n _
  apply ENNReal.continuous_ofReal.comp
  fun_prop

theorem calibrated_poisson {P : ℝ → Measure Ω} {F : Ω → W} {N : ℕ → Ω → ℕ} {Z : Ω → ℕ}
    {v : ℕ → ℝ≥0} {D : W → ℕ → ℕ → ℕ} {a : ℝ≥0}
    (prob : ∀ r, 0 < r → IsProbabilityMeasure (P r)) (mf : Measurable F)
    (mz : Measurable Z) (mn : ∀ k, Measurable (N k))
    (md : ∀ k n, Measurable (fun w => D w k n))
    (hg : ∀ k, (2:ℝ)^k ≤ v k)
    (same : ∀ r, 0 < r → ∀ t, 0 < t → (P r).map F = (P t).map F)
    (leaf : ∀ r, 0 < r → (P r).map Z = poissonMeasure (r.toNNReal * a))
    (upper : ∀ r, 0 < r → ∀ k, (P r).map (N k) = poissonMeasure (r.toNNReal * v k))
    (realized : ∀ r, 0 < r → ∀ᵐ x ∂P r, ∀ k, D (F x) k (N k x) = Z x)
    (mono : ∀ r, 0 < r → ∀ᵐ x ∂P r, ∀ k, Monotone (D (F x) k))
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂P r, ∀ᶠ k in atTop, D (F x) k ⌊r*(v k : ℝ)⌋₊ = Z x := by
  obtain ⟨hp,hv⟩ := geometric_growth hg
  suffices CommonCounts P F N Z (fun k => v k) D from this.calibrated hr
  refine ⟨prob,mf,mz,md,fun k => hp k,same,?_,realized,mono,?_⟩
  · intro m t ht
    apply (poisson_cdf m a).continuousAt.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with b hb
    rw [← Measure.map_apply mz measurableSet_Iic,leaf b hb]
  · intro t ht
    have := prob t ht
    simpa only [Real.coe_toNNReal _ ht.le] using density_limit mn (upper t ht) hp hv

theorem decoded_poisson {P : ℝ → Measure Ω} {F : Ω → W} {N : ℕ → Ω → ℕ} {Z : Ω → ℕ}
    {v : ℕ → ℝ≥0} {D : W → ℕ → ℕ → ℕ} {a : ℝ≥0}
    (prob : ∀ r, 0 < r → IsProbabilityMeasure (P r)) (mf : Measurable F)
    (mz : Measurable Z) (mn : ∀ k, Measurable (N k))
    (md : ∀ k n, Measurable (fun w => D w k n))
    (hg : ∀ k, (2:ℝ)^k ≤ v k)
    (same : ∀ r, 0 < r → ∀ t, 0 < t → (P r).map F = (P t).map F)
    (leaf : ∀ r, 0 < r → (P r).map Z = poissonMeasure (r.toNNReal * a))
    (upper : ∀ r, 0 < r → ∀ k, (P r).map (N k) = poissonMeasure (r.toNNReal * v k))
    (realized : ∀ r, 0 < r → ∀ᵐ x ∂P r, ∀ k, D (F x) k (N k x) = Z x)
    (mono : ∀ r, 0 < r → ∀ᵐ x ∂P r, ∀ k, Monotone (D (F x) k))
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂P r, Rain.decode r (fun k => v k) (D (F x)) = Z x := by
  exact (calibrated_poisson prob mf mz mn md hg same leaf upper realized mono hr).mono
    fun _ h => Rain.eventualValue_eq h

end UniversalPoisson.Tree
