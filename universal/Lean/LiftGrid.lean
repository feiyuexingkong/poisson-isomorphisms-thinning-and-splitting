module

public import RecoverRain

@[expose] public section

/-! # One Borel recovery function works for all rational observations and an extra time -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Rain
open Config UniversalPoisson.Tree UniversalPoisson.Tree.Forest

open Metric

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
  {ρ : Measure (Config (E × ℝ))} {η : Measure E} {P : ℝ≥0 → Measure (Config E)}


def grid (b : Rate) : Option ℚ → Rate
  | none => b
  | some u => tick u

def observe (b : Rate) (x : Config (E × ℝ)) : Option ℚ → Config E :=
  fun i => projection (grid b i) x

theorem observe_meas (b : Rate) : Measurable (observe (E := E) b) :=
  Measurable.of_eval fun _ => slab_meas _ _

variable [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E] [Nonempty E]
  [NullSingletonClass η]

theorem lift_grid (q : Poisson (base η) 1 ρ) (hp : ∀ r, 0 < r → Poisson η r (P r)) :
    ∃ f : (ℚ → Config E) → Config (E × ℝ), Measurable f ∧
      ∀ b : Rate,
        MeasurePreserving (fun w => f (w ∘ some)) (ρ.map (observe b)) ρ ∧
        ∀ᵐ w ∂ρ.map (observe b), projection b (f (w ∘ some)) = w none := by
  obtain ⟨f,d,h,_⟩ := (ticks_iso q hp).symmetric
  refine ⟨f,d.mp.measurable,fun b => ?_⟩
  have m : Measurable (fun w : Option ℚ → Config E => f (w ∘ some)) :=
    d.mp.measurable.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  constructor
  · refine ⟨m,?_⟩
    have l := d.mp.map_eq
    rw [Measure.map_map d.mp.measurable samplePath_meas] at l
    rw [Measure.map_map m (observe_meas b)]
    exact l
  · apply (ae_map_iff (observe_meas b).aemeasurable (measurableSet_eq_fun
      ((slab_meas 0 b.val).comp m) (measurable_pi_apply none))).mpr
    exact h.mono fun _ e => congrArg (projection b) e

end UniversalPoisson.Rain
