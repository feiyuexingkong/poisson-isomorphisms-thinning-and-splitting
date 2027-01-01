module

public import SeedRouting

@[expose] public section

/-!
# The marked marginal on an entire field

Each color is analyzed using its own report, reference frames and
addresses. Correlations between the two colors are unrestricted.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I S : Type*} {m : ℕ} [MeasurableSpace S] [StandardBorelSpace S]
  [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
  {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
  {μ : Measure (Cloud S)} [IsProbabilityMeasure μ]
  {ρ : Measure (Sight S m)} [IsProbabilityMeasure ρ]
  {R : Cloud S → Report S m}
  {j : Route I S m} {f : Source I S m}

def compileReports (R : Cloud S → Report S m) (X : I → Cloud S) : Reports I S m :=
  R ∘ X

def markField (R : Cloud S → Report S m) (j : Route I S m) (f : Source I S m) :=
  output j f ∘ compileReports R

lemma markField_meas (mR : Measurable R) (mj : RouteMeas j) (mf : SourceMeas f) :
    Measurable (markField R j f) :=
  (output_meas mj mf).comp (Measurable.of_eval fun i => mR.comp (measurable_pi_apply i))

lemma refresh_field (I : Type*) (mR : Measurable R)
    (hρ : μ.map (Prod.fst ∘ R) = ρ)
    (h : Refresh ν (μ.map R)) :
    (Measure.infinitePi fun _ : I => μ).map (compileReports R) =
      ((Measure.infinitePi fun _ : I => ρ).prod (seeds I)).map (reroll ν) := by
  have := (Measure.isProbabilityMeasure_map_iff mR.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  have a : MeasurePreserving R μ (μ.map R) := ⟨mR,rfl⟩
  have b : MeasurePreserving (rebuild ν) (ρ.prod unitLaw) (μ.map R) := by
    refine ⟨rebuild_meas ν,?_⟩
    unfold Refresh at h
    rw [Measure.map_map measurable_fst mR,hρ] at h
    exact h.symm
  exact (coords (I := I) (fun _ => a)).map_eq.trans
    ((coords (fun _ => b)).comp (zip_mp I ρ unitLaw)).map_eq.symm

theorem field_mp {r : ℝ} [IsProbabilityMeasure (process ν r)]
    [IsProbabilityMeasure (process (ν.prod unitLaw) r)] (mR : Measurable R)
    (hρ : μ.map (Prod.fst ∘ R) = ρ)
    (fresh : Refresh ν (μ.map R))
    (law : μ.map (fun X => (R X).1.1) = process ν r)
    (mj : RouteMeas j) (mf : SourceMeas f)
    (w : ∀ᵐ v ∂Measure.infinitePi (fun _ : I => ρ), Works ν f v)
    (h : ∀ᵐ p ∂(Measure.infinitePi (fun _ : I => ρ)).prod (seeds I), Serves j p) :
    MeasurePreserving (markField R j f) (Measure.infinitePi fun _ => μ)
      (Measure.infinitePi fun _ => process (ν.prod unitLaw) r) := by
  have a : MeasurePreserving Prod.fst ρ (process ν r) := by
    refine ⟨measurable_fst,?_⟩
    rw [← hρ,Measure.map_map measurable_fst (measurable_fst.comp mR)]
    exact law
  have b : Measurable (compileReports (I := I) R) :=
    Measurable.of_eval fun i => mR.comp (measurable_pi_apply i)
  refine ⟨markField_meas mR mj mf,?_⟩
  rw [markField,← Measure.map_map (output_meas mj mf) b,refresh_field I mR hρ fresh,
    Measure.map_map (output_meas mj mf) reroll_meas]
  exact (output_mp (coords fun _ => a) mj mf w h).map_eq

end Binary
end PoissonGroups
