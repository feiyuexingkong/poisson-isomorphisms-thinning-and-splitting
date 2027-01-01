module

public import Threat

@[expose] public section

/-! # A conditional lower bound under every threatening geometry -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

omit [NeZero d] in
theorem outer_cost {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : Measure α} {n : Measure β} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    {S : Set (α × β)} {D : Set β} {c : ℝ} (l : 0 ≤ c)
    (s : MeasurableSet S) (d : MeasurableSet D)
    (h : ∀ᵐ y ∂n, y ∈ D → c ≤ m.real ((fun x => (x,y)) ⁻¹' S)) :
    c * n.real D ≤ (m.prod n).real S := by
  have a : ENNReal.ofReal c * n D ≤ m.prod n S := by
    rw [Measure.prod_apply_symm s,← lintegral_indicator_const d]
    apply lintegral_mono_ae
    filter_upwards [h] with y hy
    by_cases e : y ∈ D
    · rw [indicator_of_mem e]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (hy e)
    rw [indicator_of_notMem e]
    exact bot_le
  have b := ENNReal.toReal_mono (measure_ne_top _ _) a
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal l] at b

variable {R : ℝ} {t : CodeTable d} {A : AbsMap d} {y : Process d}

theorem conditioned (P : Poisson volume r μ) (hr : 0 < r)
    (h : ∀ᵐ x ∂μ, Recorded t x y (A (x,y))) (e : chart y ∈ threat d R)
    {V : Set (Process d)} (m : MeasurableSet V) {Good : Process d → Prop}
    (full : ∀ᵐ x ∂μ, Good x)
    (copy : ∀ x x', Good x → Good x' → x ∉ V → x' ∉ V →
      Match (IsometryEquiv.refl _) (2*R) x x' →
      cut (ball 0 1) (A (x,y)) = cut (ball 0 1) (A (x',y))) :
    cost d r ≤ μ.real V := by
  have := P.prob
  obtain ⟨k,i,j,l,b,a,u,v,n,p,q,f,g⟩ := e
  obtain ⟨_,hz⟩ := h.exists
  have t := contest hz.reg u v n p q f g
  refine t.cost_bound P hr m (full.and h) ?_
  rintro x x' ⟨hx,dx⟩ ⟨hx',dx'⟩ ex ex' ⟨w,s,c⟩
  exact c (dx.same_child dx' i k j a u p b (copy x x' hx hx' ex ex' w) s)

end UniversalPoisson.Local
