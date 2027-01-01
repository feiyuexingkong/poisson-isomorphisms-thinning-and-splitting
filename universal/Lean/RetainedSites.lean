module

public import MarkedPacking

@[expose] public section

/-! # Exact retained-site avoidance at a finite packing -/
open Set Function Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Clusters
open Config Sites Codes Tree.Forest

variable {d : ℕ} [NeZero d] {r : ℝ≥0} {μ : Measure (Process d)}

theorem weighted_miss (P : Poisson volume r μ) {q : ℝ} (hq : q ≤ 1) :
    unitLaw (Ici q) * μ (hit 0) + missRate μ = 1 - ENNReal.ofReal q * μ (hit 0) := by
  have := P.prob
  have h : unitLaw (Ici q) + ENNReal.ofReal q = 1 := by
    rw [← unit_cdf hq,← measure_congr (Iio_ae_eq_Iic (μ := unitLaw)),
      ← compl_Iio,add_comm,measure_add_measure_compl measurableSet_Iio,measure_univ]
  have e : (unitLaw (Ici q) * μ (hit 0) + missRate μ) + ENNReal.ofReal q * μ (hit 0) = 1 := by
    rw [add_right_comm,← add_mul,h,one_mul,missRate,
      measure_add_measure_compl (hit_meas _),measure_univ]
  rw [← e,ENNReal.add_sub_cancel_right
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]

abbrev law (μ : Measure (Process d)) :=
  (μ.map (realized d).describe).prod (seeds ℕ)

theorem retained_avoid (P : Poisson volume r μ) (hr : 0 < r)
    {p : ℕ → Space d} (sep : ∀ i j, i < j → 100 ≤ dist (p i) (p j))
    (n : ℕ) {q : ℝ} (hq : q ≤ 1) :
    law μ (noLive p n q) = (1 - ENNReal.ofReal q * μ (hit 0)) ^ n := by
  have := P.prob
  have m := noLive_meas p n q
  rw [law,Measure.prod_apply m,lintegral_map (measurable_measure_prodMk_left m)
    (realized d).describe_meas,← weighted_miss P hq,← pack_weight P sep]
  exact lintegral_congr_ae ((plentiful P hr).mono fun _ h => seed_test h sep n q)

theorem retained_hit (P : Poisson volume r μ) (hr : 0 < r)
    {p : ℕ → Space d} (sep : ∀ i j, i < j → 100 ≤ dist (p i) (p j))
    {q : ℝ} (lq : 0 < q) (hq : q ≤ 1) :
    ∀ᵐ w ∂law μ, ∃ j i : ℕ, dist (numbered 0 w.1.1 i) (p j) < 1/2 ∧ w.2 i < q := by
  have l : 1 - ENNReal.ofReal q * μ (hit 0) < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (mul_ne_zero (ENNReal.ofReal_pos.mpr lq).ne' (hit_positive P hr _).ne')
  apply ae_iff.mpr
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one l)
    (Eventually.of_forall fun n => ?_))
  rw [← retained_avoid P hr sep n hq]
  exact measure_mono fun _ bad j i a => le_of_not_gt fun b => bad ⟨j,i,a,b⟩

end UniversalPoisson.Clusters
