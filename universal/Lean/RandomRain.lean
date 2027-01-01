module

public import RandomLaw

@[expose] public section

/-! # Space-time recovery conditionally on the random hierarchy -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config Forest

namespace CellsData

open Rain

variable {T E I H : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [BorelSpace E] [Nonempty E]
    {η : Measure E} [SFinite η] [NullSingletonClass η] {A : T → Set E}
    (d : CellsData η A) [MeasurableSpace H] [Countable I]
    {P : ℝ≥0 → Measure (Config E)} {S : H → Set I} {t : H → I → T}
    {ν : Measure H} [IsProbabilityMeasure ν] {ρ : Measure (Config (E × ℝ))}

theorem rain (hp : ∀ r, 0 < r → Poisson η r (P r))
    (ms : ∀ i, MeasurableSet {h | i ∈ S h}) (mt : Measurable t)
    (h : ∀ᵐ w ∂ν, ∃ l : S w → ℕ, d.Hierarchy (t w ∘ Subtype.val) l)
    (q : Poisson (base η) 1 ρ) :
    ∃ Z : H × (I → ℝ) → Config (E × ℝ),
      MeasurePreserving (keepFirst Z) (ν.prod (seeds I)) (ν.prod ρ) ∧
      ∀ b : Rate, ∀ᵐ z ∂ν.prod ((P b.val).prod (seeds I)),
        projection b (Z (keepFirst (d.randomRecord S t) z)) = z.2.1 := by
  have := q.prob
  obtain ⟨D,a⟩ := d.random_inverse hp ms mt h
  obtain ⟨f,_,lift⟩ := lift_grid q hp
  let Z : H × (I → ℝ) → Config (E × ℝ) := fun p => f (fun u => D (tick u) p)
  have k (b : Rate) : MeasurePreserving (keepFirst fun w i => D (grid b i) w)
      (ν.prod (seeds I)) (ν.prod (ρ.map (observe b))) := a.law hp h q (grid b)
  refine ⟨Z,?_,fun b => ?_⟩
  · let b : Rate := ⟨1,one_pos⟩
    have := (Measure.isProbabilityMeasure_map_iff (observe_meas b).aemeasurable).mpr q.prob
    exact ((MeasurePreserving.id ν).prod (lift b).1).comp (k b)
  · have := (hp _ b.property).prob
    have m := (d.active_random hp ms mt h b.property).mp
    have g : MeasurePreserving (fun z i => D (grid b i) (keepFirst (d.randomRecord S t) z))
        (ν.prod ((P b.val).prod (seeds I))) (ρ.map (observe b)) :=
      measurePreserving_snd.comp ((k b).comp m)
    filter_upwards [g.quasiMeasurePreserving.ae (lift b).2,(a b).2] with z hz e
    exact hz.trans e

end CellsData

end UniversalPoisson.Tree
