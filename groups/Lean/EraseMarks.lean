module

public import IndependentPartition

@[expose] public section

/-!
# Forgetting marks preserves each full probability law
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
open UniversalPoisson.Codes (unitLaw)
open PoissonGroups.Labels

variable {I : Type*} {w : I → ℝ≥0} {b : ℝ≥0}
  {S : Scene η} {Y : MarkedMap E} {μ : Measure (Config E)}


def erase (Y : MarkedMap E) (X : Config E) : Config E := cut {z | present Y X z} X

namespace Painted

variable (h : Painted S Y)
include h

lemma mem (X : Config E) (z : E) : z ∈ (erase Y X).pts ↔ present Y X z := by
  refine ⟨fun u => u.2,fun a => ⟨?_,a⟩⟩
  obtain ⟨m,k⟩ := a
  exact h.sub X z m k

lemma erased_agree {X Z : Config E} {x : E} {s : ℝ} (e : agrees Y x s X Z) :
    Agree x s (erase Y X) (erase Y Z) := by
  intro z hz
  rw [h.mem,h.mem]
  exact exists_congr (e z hz)

lemma erased_equiv {g : E ≃ᵢ E} (hg : g ∈ S.moves) (X : Config E) :
    erase Y (carry g X) = carry g (erase Y X) := by
  apply Config.ext
  ext z
  obtain ⟨y,rfl⟩ := g.surjective z
  rw [carry_mem,h.mem,h.mem]
  exact exists_congr (h.equiv g hg X y)

lemma avoid (A : Set E) :
    erase Y ⁻¹' miss A = Y ⁻¹' miss (A ×ˢ univ) := by
  ext X
  rw [mem_preimage,missing,mem_preimage,missing]
  constructor
  · rintro u ⟨z,m⟩ hh hz
    exact u z ((h.mem X z).mpr ⟨m,hh⟩) hz.1
  intro u z hz a
  obtain ⟨m,hh⟩ := (h.mem X z).mp hz
  exact u (z,m) hh ⟨a,mem_univ _⟩

variable [ProperSpace E] [BorelSpace E]

lemma erase_meas : Measurable (erase Y) := by
  apply measurable_generateFrom (s := generators E)
  rintro _ ⟨A,ma,_,rfl⟩
  rw [h.avoid]
  exact h.meas (miss_all (ma.prod MeasurableSet.univ))

lemma erase_law [NullSingletonClass η] [IsFiniteMeasureOnCompacts η]
    (P : Poisson (η.prod unitLaw) b (μ.map Y)) :
    Poisson η b (μ.map (erase Y)) := by
  have prob := (Measure.isProbabilityMeasure_map_iff h.meas.aemeasurable).mp P.prob
  refine poisson_of_void ((Measure.isProbabilityMeasure_map_iff
    h.erase_meas.aemeasurable).mpr prob) ?_
  intro A ma ba
  have eq : (η.prod unitLaw) (A ×ˢ univ) = η A := by
    rw [Measure.prod_prod,measure_univ,mul_one]
  have m : MeasurableSet (A ×ˢ (univ : Set ℝ)) := ma.prod MeasurableSet.univ
  rw [Measure.map_apply h.erase_meas (measurable_miss ma ba),h.avoid,
    ← Measure.map_apply h.meas (miss_all m),avoid_finite P m
      (by rw [eq]; exact ba.measure_lt_top.ne),
    measureReal_def,eq,measureReal_def]

end Painted
end Homogeneous
