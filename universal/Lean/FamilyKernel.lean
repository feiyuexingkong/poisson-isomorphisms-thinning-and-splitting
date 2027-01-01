module

public import PoissonWindows
public import Mathlib.Probability.Kernel.Composition.MapComap

@[expose] public section

/-!
# Jointly measurable parameter families of point process laws

Avoidance probabilities on bounded windows determine measurability of
the entire probability kernel, without choosing any enumeration.
-/
open MeasureTheory MeasurableSpace Set Function Bornology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace UniversalPoisson

variable {E T : Type*} [MetricSpace E] [MeasurableSpace E] [MeasurableSpace T]
open Config

theorem measurable_of_avoidance {P : T → Measure (Config E)}
    (hp : ∀ t, IsProbabilityMeasure (P t))
    (h : ∀ A : Set E, MeasurableSet A → IsBounded A → Measurable (fun t => P t (miss A))) :
    Measurable P := by
  apply Measure.measurable_of_measurable_coe
  apply induction_on_inter (s := generators E)
    (C := fun B _ => Measurable (fun t => P t B)) rfl isPi
  · simp
  · rintro _ ⟨A,ha,ba,rfl⟩
    exact h A ha ba
  · intro B hb ih
    have e : (fun t => P t Bᶜ) = (fun t => 1 - P t B) := by
      funext t
      rw [measure_compl hb (measure_ne_top _ _),measure_univ]
    rw [e]
    exact measurable_const.sub ih
  · intro f hf hm ih
    simp only [measure_iUnion hf hm]
    exact Measurable.tsum ih

theorem measurable_poisson_family {η : Measure E} {P : T → Measure (Config E)}
    {r : T → ℝ≥0} (hr : Measurable r) (h : ∀ t, Poisson η (r t) (P t)) :
    Measurable P := by
  apply measurable_of_avoidance (fun t => (h t).prob)
  intro A ha ba
  simp only [fun t => (h t).avoid ha ba]
  exact (((measurable_coe_nnreal_real.comp hr).neg.mul measurable_const).exp).ennreal_ofReal

def familyKernel {η : Measure E} {P : T → Measure (Config E)}
    {r : T → ℝ≥0} (hr : Measurable r) (h : ∀ t, Poisson η (r t) (P t)) :
    Kernel T (Config E) := ⟨P,measurable_poisson_family hr h⟩

instance {η : Measure E} {P : T → Measure (Config E)}
    {r : T → ℝ≥0} (hr : Measurable r) (h : ∀ t, Poisson η (r t) (P t)) :
    IsMarkovKernel (familyKernel hr h) := ⟨fun t => (h t).prob⟩

end UniversalPoisson
