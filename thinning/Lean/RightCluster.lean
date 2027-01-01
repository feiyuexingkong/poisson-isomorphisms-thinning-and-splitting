module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# One-sided cluster sets

For a continuous real function on the positive half-line, eventual
outer bounds and frequent inner bounds give the entire interval.
-/
open Filter Set
open scoped Topology
noncomputable section
namespace EquivariantThinning
namespace TV

def rightLimits (f : ℝ → ℝ) :=
  {y | ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝[>] 0) ∧ Tendsto (f ∘ a) atTop (𝓝 y)}

variable {f : ℝ → ℝ} {l u y : ℝ}

theorem right_outer
    (lo : ∀ z < l, ∀ᶠ x in 𝓝[>] (0 : ℝ), z < f x)
    (hi : ∀ z > u, ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < z) :
    rightLimits f ⊆ Icc l u := by
  rintro y ⟨a,ha,h⟩
  constructor
  · by_contra! e
    obtain ⟨z,hz,hz'⟩ := exists_between e
    have z1 := h.eventually (gt_mem_nhds hz)
    obtain ⟨n,h1,h2⟩ := (z1.and (ha.eventually (lo z hz'))).exists
    exact h2.not_ge h1.le
  · by_contra! e
    obtain ⟨z,hz,hz'⟩ := exists_between e
    have z1 := h.eventually (lt_mem_nhds hz')
    obtain ⟨n,h1,h2⟩ := (z1.and (ha.eventually (hi z hz))).exists
    exact h2.not_ge h1.le

lemma approximate_value (h : ContinuousOn f (Ioi 0))
    (low : ∀ z > y, ∃ᶠ x in 𝓝[>] (0 : ℝ), f x < z)
    (high : ∀ z < y, ∃ᶠ x in 𝓝[>] (0 : ℝ), z < f x) :
    MapClusterPt y (𝓝[>] (0 : ℝ)) f := by
  rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  intro ε he
  rw [(nhdsGT_basis _).frequently_iff]
  intro δ hd
  obtain ⟨a,ha,fa⟩ := (nhdsGT_basis _).frequently_iff.mp
    (low (y+ε) (by linarith)) δ hd
  obtain ⟨b,hb,fb⟩ := (nhdsGT_basis _).frequently_iff.mp
    (high (y-ε) (by linarith)) δ hd
  by_cases a1 : y-ε < f a
  · refine ⟨a,ha,?_⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [fa,a1]
  by_cases b1 : f b < y+ε
  · refine ⟨b,hb,?_⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [fb,b1]
  have hc : ContinuousOn f (Ioo 0 δ) := h.mono (fun _ h => h.1)
  obtain ⟨x,hx,fx⟩ := isPreconnected_Ioo.intermediate_value ha hb hc
    (show y ∈ Icc (f a) (f b) from ⟨by linarith,by linarith⟩)
  exact ⟨x,hx,by rw [fx]; exact Metric.mem_ball_self he⟩

theorem right_inner (h : ContinuousOn f (Ioi 0))
    (low : ∀ z > l, ∃ᶠ x in 𝓝[>] (0 : ℝ), f x < z)
    (high : ∀ z < u, ∃ᶠ x in 𝓝[>] (0 : ℝ), z < f x) :
    Icc l u ⊆ rightLimits f := by
  rintro y ⟨hy,hy'⟩
  have m := approximate_value h (y := y)
    (fun z hz => low z (hy.trans_lt hz)) (fun z hz => high z (hz.trans_le hy'))
  obtain ⟨a,ha,h'⟩ := m.exists_seq_tendsto
  exact ⟨a,h',ha⟩

end TV
end EquivariantThinning
