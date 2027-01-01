module

public import Sufficient

@[expose] public section

/-! # The first product step has a smaller order failure cost -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

omit [NeZero d] in
theorem pull_cost {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ma : Measure α} {mb : Measure β} [IsFiniteMeasure mb] {f : α → β}
    (mp : MeasurePreserving f ma mb) (s : Set β) :
    ma.real (f ⁻¹' s) ≤ mb.real s := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine (measure_mono (preimage_mono (subset_toMeasurable mb s))).trans_eq ?_
  rw [mp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
    measure_toMeasurable]

theorem source_cost (P : Poisson volume r μ) (hr : 0 < r) :
    ∃ H : ℝ, 0 < H ∧ ∀ R : ℝ, 400*d ≤ R → 0 < R →
      (law μ).real (failedSource d R) ≤ H / (R^d)^2 := by
  have := law_prob P
  obtain ⟨t,ht⟩ := net_exists d
  obtain ⟨c,hc,b⟩ := holes P hr
  refine ⟨(t.card + 1)*2 / c^2,by positivity,fun R h l => ?_⟩
  have f (o : Space d) : (law μ).real (univ ∩ hole o R 1) ≤ Real.exp (-(c*R^d)) := by
    rw [univ_inter]
    have z := ENNReal.toReal_mono ENNReal.ofReal_ne_top (b o R 1 h zero_le_one le_rfl)
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le,mul_one,neg_mul] at z
  have z := cover_cost ht l f 0 0
  rw [pow_zero,mul_one,pow_one,univ_inter] at z
  apply z.trans
  have e : Real.exp (-(c*R^d)) ≤ 2 / (c*R^d)^2 := by
    have y := Real.pow_div_factorial_le_exp (c*R^d) (by positivity) 2
    norm_num [Nat.factorial] at y
    rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine (mul_le_mul (by linarith : (t.card:ℝ) ≤ t.card+1) e (Real.exp_pos _).le
    (by positivity)).trans_eq ?_
  field_simp

theorem chart_law (Q : Poisson volume b ν) (hb : 0 < b) :
    MeasurePreserving chart ν (law ν) := by
  have := Q.prob
  have pr : IsProbabilityMeasure (ν.map data) := base_probability (realized d).describe_meas
  exact measurePreserving_fst.comp
    (((openMarks_iso (ν.map data) ℕ).comp (site_decomposition Q hb)).mp)

end UniversalPoisson.Local
