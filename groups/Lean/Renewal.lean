module

public import BallActivation

@[expose] public section

/-!
# Redrawing the reports while retaining the exterior
-/

open MeasureTheory MeasurableSpace Set Filter Function
open UniversalPoisson.Codes FinitePoissonSplitting IIDCloud
open PoissonGroups PoissonGroups.Binary EquivariantThinning.Cube
open scoped ENNReal

noncomputable section
namespace Homogeneous
variable {E : Type*} [MeasurableSpace E]
variable {T H : Type*} [MeasurableSpace T] [MeasurableSpace H]
    {μ : Measure T} [IsProbabilityMeasure μ]
    {δ : Measure H} [IsProbabilityMeasure δ]
    {κ : Measure (Cloud E)} [IsProbabilityMeasure κ]
    {x : T → H} {c : T → ℕ → Cloud E}


abbrev Series (κ : Measure (Cloud E)) := Measure.infinitePi (fun _ : ℕ => κ)

omit [IsProbabilityMeasure μ] in
lemma reported {R : Cloud E → Report E 2} (m : Measurable R)
    (h : MeasurePreserving (fun t => (x t,c t)) μ (δ.prod (Series κ))) :
    MeasurePreserving (fun t => (x t,compileReports R (c t))) μ
      (δ.prod (Measure.infinitePi fun _ : ℕ => κ.map R)) := by
  have := (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure κ)
  have w : MeasurePreserving R κ (κ.map R) := ⟨m,rfl⟩
  exact ((MeasurePreserving.id δ).prod (coords (I := ℕ) fun _ => w)).comp h

variable [StandardBorelSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {R : Cloud E → Report E 2}

theorem renewal (m : Measurable R) (fresh : Refresh ν (κ.map R))
    (h : MeasurePreserving (fun t => (x t,c t)) μ (δ.prod (Series κ))) :
    MeasurePreserving (fun d : T × (ℕ → ℝ) =>
      (x d.1,reroll ν (observed (compileReports R (c d.1)),d.2)))
      (μ.prod (seeds ℕ)) (δ.prod (Measure.infinitePi fun _ : ℕ => κ.map R)) := by
  let view := Prod.fst ∘ R
  have mv : Measurable view := m.fst
  have := (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure κ)
  have := (Measure.isProbabilityMeasure_map_iff mv.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure κ)
  have w : MeasurePreserving view κ (κ.map view) := ⟨mv,rfl⟩
  have b : MeasurePreserving (rebuild (m := 2) ν) ((κ.map view).prod unitLaw) (κ.map R) := by
    unfold Refresh at fresh
    rw [Measure.map_map measurable_fst m] at fresh
    exact ⟨rebuild_meas ν,fresh.symm⟩
  have first := ((MeasurePreserving.id δ).prod (coords (I := ℕ) fun _ => w)).comp h
  have middle := (measurePreserving_prodAssoc δ
    (Measure.infinitePi fun _ : ℕ => κ.map view) (seeds ℕ)).comp
      (first.prod (MeasurePreserving.id (seeds ℕ)))
  have last := (coords (I := ℕ) fun _ => b).comp (zip_mp ℕ (κ.map view) unitLaw)
  exact ((MeasurePreserving.id δ).prod last).comp middle

end Homogeneous
