module

public import TwoWay
public import InputLaw

@[expose] public section

/-!
# A fixed product isomorphism at every source intensity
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

open UniversalPoisson.Codes
open ProbabilityTheory
variable [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]

variable [Nonempty E] (ν : Measure (Config E)) [IsProbabilityMeasure ν]

open UniversalPoisson.Tree.Forest (seeds)
variable {μ : Measure (Config E)} {a b : ℝ≥0}


theorem split_iso (P : Poisson η a μ) (Q : Poisson η b ν)
    (h : ∀ᵐ X ∂μ, p.Regular alone X) :
    TwoWay μ (μ.prod ν) (p.split ν) (p.pack ν) := by
  have := P.prob
  let δ := μ.prod (ν.prod (seeds ℕ))
  have x := p.realize_mp ν P h
  have y := p.recorded_mp ν Q h
  have hu : ∀ᵐ d ∂δ, p.ValidSeed d.2.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_snd.quasiMeasurePreserving.ae p.valid_ae)
  have hv : ∀ᵐ d ∂δ, p.ValidSeed (p.recorded ν d) :=
    y.quasiMeasurePreserving.ae (measurePreserving_snd.quasiMeasurePreserving.ae p.valid_ae)
  have packed : MeasurePreserving (p.pack ν) (μ.prod ν) μ := by
    have e : p.pack ν ∘ p.realize =ᵐ[δ] p.shuffle ∘ keepFirst (p.recorded ν) := by
      filter_upwards [hu] with d hd
      exact p.packed_input ν _ _ _ hd
    refine ⟨p.pack_meas ν,?_⟩
    rw [← x.map_eq,Measure.map_map (p.pack_meas ν) x.measurable,Measure.map_congr e]
    exact ((p.shuffle_mp P (h.mono fun _ hx => hx.1)).comp y).map_eq
  refine TwoWay.symm (TwoWay.of_left packed (p.split_meas ν) ?_)
  rw [← x.map_eq]
  apply (ae_map_iff x.measurable.aemeasurable
    (measurableSet_eq_fun ((p.split_meas ν).comp (p.pack_meas ν)) measurable_id)).mpr
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae h,hu,hv,p.reads_ae ν μ]
    with d good u v e
  exact p.recover_input ν good _ _ u v e


end Layout
end Homogeneous
