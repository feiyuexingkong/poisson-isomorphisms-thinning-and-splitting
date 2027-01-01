module

public import DyadicCost

@[expose] public section

/-! # Tail bound at arbitrary real radii -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable [IsProbabilityMeasure ν]
namespace Plan
variable {t : CodeTable d} {Ψ : ProductMap d} {A : AbsMap d}
    (p : Plan μ ν t Ψ A) (pb : Plan ν ν t Ψ A)
    (P : Poisson volume r μ) (hr : 0 < r) (Q : Poisson volume b ν) (hb : 0 < b)
include p pb P hr Q hb

theorem upper :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ R : ℝ in atTop,
      μ.real {x | ENNReal.ofReal R < radius Q (A ∘ Ψ) x} ≤ D / R^d := by
  have := P.prob
  obtain ⟨C,l,h⟩ := p.dyadic pb P hr Q hb
  obtain ⟨N,k⟩ := pow_unbounded_of_one_lt (400*(d:ℝ)) (by norm_num : (1:ℝ) < 2)
  refine ⟨C*804^d,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (201*(4:ℝ)^N)] with R hR
  have a : (4:ℝ)^N ≤ R/201 := by linarith
  have b : 1 ≤ R/201 := (one_le_pow₀ (by norm_num)).trans a
  obtain ⟨K,h₁,h₂⟩ := exists_nat_pow_near b (by norm_num : (1:ℝ) < 4)
  have u : N ≤ K := by
    by_contra! m
    exact (h₂.trans_le ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) m).trans a)).false
  have f := h K (k.le.trans (pow_le_pow_right₀ (by norm_num) u))
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans (f.trans ?_)
  · exact fun x hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hx
  have w : 0 < R := by linarith
  have x : R ≤ 804*4^K := by rw [pow_succ] at h₂; linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow]
  gcongr

end Plan

end UniversalPoisson.Local
