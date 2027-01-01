module

public import LiveSites
public import NoLabelTies

@[expose] public section

/-!
# Sites passing a local test of positive probability
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
variable {S : Scene η} {F : FrameFamily S} {r : ℝ}
namespace Pattern
variable {p : Layout F r} (t : Pattern p)


variable [BorelSpace E] [ProperSpace E] [NoncompactSpace E]
   [η.IsOpenPosMeasure] [NullSingletonClass η] {V : Set (Cloud E)}
   {μ : Measure (Config E)} {a : ℝ≥0} (P : Poisson η a μ) (ha : 0 < a)
   (m : MeasurableSet V)
   (pos : process (onSet η (closedBall p.w r)) (a * η.real (closedBall p.w r)) V ≠ 0)
include t P ha m pos

theorem occurs :
    ∃ d : ℝ, 0 < d ∧ μ {X | ∃ q ∈ (p.live V X).pts, dist q S.o ≤ d} ≠ 0 := by
  have := P.prob
  have h := p.protected_field
  have stable : Stable (closedBall p.w r) (p.chartAt 0) p.plentiful := by
    intro X hx Y e
    obtain ⟨a,_,c⟩ := h.stable _ _ hx Y e
    exact ⟨a,c 0⟩
  have w := protected_law P h.positive h.ma (h.mp 0) stable (h.collar 0) (h.mc 0) (h.mi 0) m
  have e : μ p.plentiful = 1 := by
    rw [← measure_univ (μ := μ)]
    apply measure_congr
    filter_upwards [t.plentiful P ha] with X hx using iff_of_true hx (mem_univ _)
  rw [e,one_mul] at w
  by_contra! no
  have z (n : ℕ) : ∀ᵐ X ∂μ, ¬ ∃ q ∈ (p.live V X).pts, dist q S.o ≤ (n:ℝ)+1 :=
    measure_eq_zero_iff_ae_notMem.mp (no _ (by positivity))
  apply pos
  rw [← w]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_all_iff.mpr z] with X hx hX
  obtain ⟨n,hn⟩ := exists_nat_gt (dist (p.anchor 0 X) S.o)
  exact hx n ⟨_,p.live_iff.mpr ⟨p.is_selected hX.1 0,hX.2⟩,by linarith⟩

theorem live_plentiful : ∀ᵐ X ∂μ, (p.live V X).pts.Infinite := by
  obtain ⟨d,hd,h⟩ := t.occurs P ha m pos
  exact (p.live_stationary m).plentiful P hd h

theorem live_tail :
    ∃ c : ℝ, 0 < c ∧ ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ x u, u₀ ≤ u →
      μ.real (StationarySites.emptyAt (p.live V) u x) ≤ Real.exp (-c*S.vol (u/2)) := by
  obtain ⟨d,hd,h⟩ := t.occurs P ha m pos
  obtain ⟨c,hc,b⟩ := (p.live_stationary m).empty_tail P hd h
  exact ⟨c,hc,2*d,by positivity,b⟩

theorem regular :
    ∀ᵐ X ∂μ, X ∈ p.plentiful ∧ (p.live V X).pts.Infinite ∧
      InjOn (p.label X) (p.sites X).pts := by
  filter_upwards [t.plentiful P ha,t.live_plentiful P ha m pos,p.labels_injective P]
    with X hx hy hz
  exact ⟨hx,hy,hz hx⟩

end Pattern
end Homogeneous
