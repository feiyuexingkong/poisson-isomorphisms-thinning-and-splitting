module

public import Hierarchy
public import ContinueForest

@[expose] public section

/-! # An arbitrary coupling specified by its two marginals and its decoded node data -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config Forest

namespace CellsData


variable {T E I : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]
    {η : Measure E} [SFinite η] [NullSingletonClass η] {A : T → Set E}
    (d : CellsData η A) {t : I → T} {l : I → ℕ}

def Fits (t : I → T) (x : Config E) (w : I → ℝ) : Prop :=
  ∀ i, d.protocol.inverseData (t i) (count (A (t i)) x) (w i) =
    d.datum (t i,cut (A (t i)) x)

variable {P : ℝ≥0 → Measure (Config E)} {r : ℝ≥0}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Config E} {Z : Ω → I → ℝ}

structure Realizes (d : CellsData η A) (t : I → T) (p : Measure (Config E))
    (μ : Measure Ω) (X : Ω → Config E) (Z : Ω → I → ℝ) : Prop where
  first : MeasurePreserving X μ p
  field_mp : MeasurePreserving Z μ (seeds I)
  fits : ∀ᵐ o ∂μ, d.Fits t (X o) (Z o)

theorem realization [Countable I] (hp : Poisson η r (P r)) (h : d.Nested t l) :
    d.Realizes t (P r) ((P r).prod (seeds I)) Prod.fst (d.write t) := by
  have q := d.records hp h
  exact ⟨measurePreserving_fst,⟨d.write_meas,q.1⟩,q.2.mono fun _ a i => (a i).1⟩

end CellsData

end UniversalPoisson.Tree
