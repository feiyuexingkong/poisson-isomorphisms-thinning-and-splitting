module

public import CoverCost

@[expose] public section

/-! # Joint exponential estimate without any spatial exclusion -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

variable [NeZero d]

theorem law_prob (P : Poisson volume r μ) : IsProbabilityMeasure (law μ) := by
  have := P.prob
  have : IsProbabilityMeasure (μ.map (realized d).describe) :=
    ⟨by rw [Measure.map_apply (realized d).describe_meas MeasurableSet.univ,
      preimage_univ,measure_univ]⟩
  unfold law
  infer_instance

theorem awake_bound (P : Poisson volume r μ) (hr : 0 < r)
    {s : ℝ} (hs : s ≤ 1) (l : 0 ≤ s) : (law μ).real (awake d s) ≤ s := by
  have := law_prob P
  have h := mixed_hole P hr hs le_rfl 0 0
  have e : hole (0 : Space d) 0 s = univ := eq_univ_of_forall
    fun _ _ h => (not_lt_of_ge dist_nonneg h).elim
  rw [e,inter_univ,measure_univ,mul_one] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal l)

theorem joint_exp (P : Poisson volume r μ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (o : Space d) (a s q : ℝ), 400*d ≤ a → 0 ≤ s → s ≤ q → q ≤ 1 →
      (law μ).real (awake d s ∩ hole o a q) ≤ s * Real.exp (-c * q * a^d) := by
  obtain ⟨c,l,b⟩ := holes P hr
  refine ⟨c,l,fun o a s q ha hs h hq => ?_⟩
  have e := (mixed_hole P hr (h.trans hq) h o a).trans
    (mul_le_mul_of_nonneg_left (b o a q ha (hs.trans h) hq) bot_le)
  have z := ENNReal.toReal_mono (by finiteness) e
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hs,ENNReal.toReal_ofReal (Real.exp_pos _).le] at z

end UniversalPoisson.Levels
