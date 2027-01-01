module

public import EmissionVoid
public import MetricCounts

@[expose] public section

/-!
# The marked Poisson law of the emitted points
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
open PoissonGroups (avoid avoid_meas process_avoid)

open PoissonGroups.Labels (Draw)
variable {I : Type*} {w : I → ℝ} {v : ℝ≥0} (d : Draw w v) (i : I)
    (u : Source E) (f : Cloud E → Cloud E)


variable [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]
    {μ : Measure (Config E)} {a : ℝ≥0} {f}

lemma output_avoid (P : Poisson η v μ) (good : ∀ᵐ X ∂μ, p.Regular u.V X)
    (h : SideLaw p.refLaw (p.mass v) (p.mass a) u f)
    (hv : 0 < v) (ha : 0 < a) (e : w i = a)
    {U : Set (E × ℝ)} (m : MeasurableSet U) (b : Horizontal U) :
    μ (p.output d i u h.sub ⁻¹' miss U) =
      ENNReal.ofReal (Real.exp (-(a:ℝ) * (η.prod unitLaw).real U)) := by
  have eq : p.output d i u h.sub ⁻¹' miss U =ᵐ[μ] p.score u f ⁻¹' p.checked d i U := by
    filter_upwards [good] with X hx using p.output_checked d i u h.sub hx.1
  rw [measure_congr eq,(p.score_law P good h).measure_preimage
    (p.checked_meas d i m).nullMeasurableSet]
  exact p.checked_void d i P (good.mono fun _ hx => hx.1) hv ha e m b

theorem output_poisson (P : Poisson η v μ) (good : ∀ᵐ X ∂μ, p.Regular u.V X)
    (h : SideLaw p.refLaw (p.mass v) (p.mass a) u f)
    (hv : 0 < v) (ha : 0 < a) (e : w i = a) :
    Poisson (η.prod unitLaw) a (μ.map (p.output d i u h.sub)) := by
  have m := p.output_meas d i u h.sub h.meas
  refine poisson_of_void ((Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr P.prob) ?_
  intro U mu bu
  rw [Measure.map_apply m (measurable_miss mu bu)]
  exact p.output_avoid d i u P good h hv ha e mu bu.image_fst

end Layout
end Homogeneous
