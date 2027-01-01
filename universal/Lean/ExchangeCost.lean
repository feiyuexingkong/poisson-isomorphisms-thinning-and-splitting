module

public import PatternMass

@[expose] public section

/-! # Uniform conditional price of disagreeing remote counts -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

def cost (d : ℕ) (r : ℝ≥0) := (pm d r 0 * pm d r 1)^2/2

theorem cost_pos (d : ℕ) (hr : 0 < r) : 0 < cost d r := by
  unfold cost
  have := pm_pos d hr 0
  have := pm_pos d hr 1
  positivity

variable {U C : Set (Space d)} {s t : Space d} {R : ℝ}

omit [NeZero d] in
theorem Contest.cost_bound (g : Contest R U C s t) (P : Poisson volume r μ) (hr : 0 < r)
    {V : Set (Process d)} (m : MeasurableSet V) {Good : Process d → Prop}
    (full : ∀ᵐ x ∂μ, Good x)
    (deny : ∀ x y, Good x → Good y → x ∉ V → y ∉ V → ¬Clash R U C x y) :
    cost d r ≤ μ.real V := by
  have := P.prob
  let D := ball s 1 ∪ ball t 1
  let f := splice D
  have a : MeasurePreserving f (μ.prod μ) μ :=
    splice_law P (measurableSet_ball.union measurableSet_ball)
  have b : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  let E := pattern (ball s 1) (ball t 1) 1 0 ×ˢ pattern (ball s 1) (ball t 1) 0 1
  have p : (μ.prod μ).real E ≤ 2*μ.real V := by
    refine le_trans (b := (μ.prod μ).real (f ⁻¹' V ∪ Prod.snd ⁻¹' V)) ?_ ?_
    · apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [a.quasiMeasurePreserving.ae full,b.quasiMeasurePreserving.ae full]
        with z hz h e
      by_contra bad
      exact deny z.2 (f z) h hz (fun u => bad (Or.inr u)) (fun u => bad (Or.inl u))
        (g.exchange e.2 e.1)
    exact (measureReal_union_le _ _).trans_eq (by
      rw [a.measureReal_preimage m.nullMeasurableSet,b.measureReal_preimage m.nullMeasurableSet,
        two_mul])
  unfold E at p
  rw [measureReal_def,Measure.prod_prod,pair_mass P g.dis,pair_mass P g.dis] at p
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pm_pos d hr _).le] at p
  unfold cost
  linarith

end UniversalPoisson.Local
