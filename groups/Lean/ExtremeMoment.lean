module

public import Observable

@[expose] public section

/-!
# High even moments detect the maximum absolute value
-/

open MeasureTheory Set Function Filter TopologicalSpace
open scoped Topology ENNReal
noncomputable section
namespace PoissonGroups

theorem max_of_moments {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {κ : Measure X} [IsProbabilityMeasure κ]
    [κ.IsOpenPosMeasure] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) {r : ℝ}
    (mom : ∀ i : ℕ, r < i → (∫ x, f x ^ i ∂κ) = ∫ x, g x ^ i ∂κ)
    (x : X) : ∃ y, f x ≤ |g y| := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn ⟨x,mem_univ x⟩ hg.abs.continuousOn
  refine ⟨y,?_⟩
  by_contra! lt
  let M := |g y|
  have mn : 0 ≤ M := abs_nonneg _
  obtain ⟨c,hc,hx⟩ := exists_between lt
  have cp := mn.trans_lt hc
  let U := {z | c < f z}
  have op : IsOpen U := isOpen_lt continuous_const hf
  have up : 0 < κ.real U :=
    ENNReal.toReal_pos (op.measure_pos κ ⟨x,hx⟩).ne' (measure_ne_top _ _)
  have rp := div_nonneg mn cp.le
  have rl := (div_lt_one cp).mpr hc
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one rp rl).eventually (gt_mem_nhds up)
  obtain ⟨j,hj,hj'⟩ := (small.and (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop r))).exists
  let i := 2*j
  have ev : Even i := even_two_mul _
  have ji : j ≤ i := by unfold i; omega
  have big : r < i := hj'.trans_le (by exact_mod_cast ji)
  have hs : M^i < κ.real U * c^i := by
    rw [← div_lt_iff₀ (pow_pos cp _),← div_pow]
    exact (pow_le_pow_of_le_one rp rl.le ji).trans_lt hj
  have lo : κ.real U * c^i ≤ ∫ z, f z ^ i ∂κ := by
    rw [← smul_eq_mul,← integral_indicator_const _ op.measurableSet]
    refine integral_mono ((integrable_const _).indicator op.measurableSet)
      ((hf.pow i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
    intro z
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz]
      exact pow_le_pow_left₀ cp.le (le_of_lt hz) i
    rw [indicator_of_notMem hz]
    exact ev.pow_nonneg _
  have hi : ∫ z, g z ^ i ∂κ ≤ M^i := by
    have it : Integrable (fun z => g z ^ i) κ :=
      (hg.pow i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (integral_mono it (integrable_const (M^i)) ?_).trans (by simp)
    intro z
    change g z ^ i ≤ M^i
    rw [← ev.pow_abs (g z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy (mem_univ z)) _
  rw [mom i big] at lo
  exact hs.not_ge (lo.trans hi)

end PoissonGroups
