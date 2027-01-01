module

public import SiteScore

@[expose] public section

/-!
# All local marked clouds are independent of the exterior and its coins
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
variable {S : Scene η} {F : FrameFamily S} {r : ℝ}

namespace Layout
variable (p : Layout F r) {X Y : Config E} {q y : E}
variable [BorelSpace E] [ProperSpace E] {A B : Config E} {z : E} {V : Set (Cloud E)}

open UniversalPoisson.Codes (unitLaw)
open PoissonGroups.Binary (seeds unpack unpack_mp tape tape_meas decorate decorate_mp)

variable [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]
    {μ : Measure (Config E)} {a v : ℝ≥0} {u : Source E} {f : Cloud E → Cloud E}


abbrev scoreLaw (μ : Measure (Config E)) (a : ℝ≥0) :=
  (((μ.map p.exterior).prod (seeds ℕ)).prod
    (Series (process (p.refLaw.prod unitLaw) (p.mass a))))

lemma sequence_law (P : Poisson η v μ) (good : ∀ᵐ X ∂μ, p.Regular u.V X)
    (h : SideLaw p.refLaw (p.mass v) (p.mass a) u f) :
    MeasurePreserving (fun X => ((p.exterior X,f ∘ p.observations X),p.sequence u X)) μ
      (((μ.map p.exterior).prod (Series (process p.refLaw (p.mass a)))).prod (seeds ℕ)) := by
  have := P.prob
  have := (Measure.isProbabilityMeasure_map_iff p.exterior_meas.aemeasurable).mpr P.prob
  have := process_probability p.refLaw (p.mass_nonneg v.coe_nonneg)
  have := process_probability p.refLaw (p.mass_nonneg a.coe_nonneg)
  have obs := p.observation_law P (good.mono fun _ hx => hx.1)
  have valid := good.mono fun _ hx => p.valid hx
  have e := h.tokens (x := p.exterior) (c := p.observations) obs p.address_meas valid
  refine e.congr (e.measurable.fst.prodMk (p.sequence_meas u)) ?_
  filter_upwards [good] with X hx using Prod.ext rfl (p.issue_eq hx)

theorem score_law (P : Poisson η v μ) (good : ∀ᵐ X ∂μ, p.Regular u.V X)
    (h : SideLaw p.refLaw (p.mass v) (p.mass a) u f) :
    MeasurePreserving (p.score u f) μ (p.scoreLaw μ a) := by
  have := P.prob
  have := (Measure.isProbabilityMeasure_map_iff p.exterior_meas.aemeasurable).mpr P.prob
  have := process_probability p.refLaw (p.mass_nonneg a.coe_nonneg)
  have := process_probability (p.refLaw.prod unitLaw) (p.mass_nonneg a.coe_nonneg)
  have aa : ∀ᵐ d ∂μ.map p.exterior, Injective (p.attachIndex d) := by
    have a1 : ∀ᵐ d ∂μ.map p.exterior, d ∈ p.plentiful := by
      apply (ae_map_iff p.exterior_meas.aemeasurable p.plentiful_meas).mpr
      filter_upwards [good] with X hx
      rw [p.sites_stable (p.edits_exterior X)]
      exact hx.1
    exact a1.mono fun _ hx => p.attach_injective hx
  have ht := distribute_family (x := p.exterior) (c := fun X => f ∘ p.observations X)
    (w := p.sequence u) p.attach_meas (p.sequence_law P good h) aa
  have m := ((MeasurePreserving.id ((μ.map p.exterior).prod (seeds ℕ))).prod
    (decorate_mp p.refLaw ℕ (r := p.mass a))).comp ht
  refine m.congr (p.score_meas u h.meas) ?_
  filter_upwards [good] with X hx
  refine Prod.ext rfl (funext fun i => ?_)
  change tape (f (p.observations X i))
    (insideTape (p.attachIndex (p.exterior X)) (p.sequence u X) i) = _
  rw [p.tapeAt_eq u hx.1 i]
  rfl

end Layout
end Homogeneous
