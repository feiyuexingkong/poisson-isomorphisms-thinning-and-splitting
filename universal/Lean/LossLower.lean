module

public import ThreatLower
public import Risk

@[expose] public section

/-! # A uniform obstruction for every predictor and every Borel version -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

theorem price_absorbed {C g R : ℝ} (n : ℕ) [NeZero n] (_l : 0 < C) (h : 0 < g)
    (a : 1 ≤ R) (b : 2*C*(8^n)^2/g ≤ R) :
    C / ((R/8)^n)^2 ≤ (g/2) / R^n := by
  have r : 0 < R := by linarith
  have e := (div_le_iff₀ h).mp (b.trans (le_self_pow₀ a (NeZero.ne n)))
  rw [div_pow]
  field_simp
  nlinarith

variable [IsProbabilityMeasure ν] {t : CodeTable d} {Ψ : ProductMap d} {A : AbsMap d}

theorem Detailed.lower (p : Detailed μ ν t Ψ A) (P : Poisson volume r μ) (hr : 0 < r)
    (Q : Poisson volume b ν) (hb : 0 < b) {F : Process d → Process d}
    (m : Measurable F) (e : F =ᵐ[μ] A ∘ Ψ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop, c / R^d ≤ loss μ F R := by
  have := law_prob P
  obtain ⟨C,l,h⟩ := source_cost P hr
  obtain ⟨L,a,j⟩ := threat_lower Q hb
  let g := cost d r * L
  have t : 0 < g := mul_pos (cost_pos d hr) a
  refine ⟨g/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*C*(8^d)^2/g),eventually_ge_atTop (100:ℝ),
    eventually_ge_atTop ((3200:ℝ)*d)] with R hR r1 r2
  have r3 : 400*d ≤ R/8 := by linarith
  have r4 : 400*d ≤ R := by linarith
  have f : μ.real (bad d R) ≤ (g/2) / R^d :=
    (pull_cost (site_decomposition P hr).mp _).trans ((h (R/8) r3 (by linarith)).trans
      (price_absorbed d l t (by linarith) hR))
  have y : g/R^d ≤ cost d r * (law ν).real (threat d R) := by
    rw [show g = cost d r * L from rfl,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (j R r1 r4) (cost_pos d hr).le
  refine le_csInf (show (errors μ F R).Nonempty from
    ⟨_,id,measurable_id,rfl⟩) ?_
  rintro _ ⟨u,w,rfl⟩
  have d' := y.trans (p.risk P hr Q hb r1 w m e)
  have split : g/R^d = g/2/R^d + g/2/R^d := by ring
  exact le_of_add_le_add_left ((le_of_eq split.symm).trans (d'.trans (add_le_add_left f _)))

end UniversalPoisson.Local
