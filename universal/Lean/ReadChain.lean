module

public import PathLaw

@[expose] public section

/-! # All finite-dimensional distributions of the reconstructed process -/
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

variable {P : ℝ≥0 → Measure (Config E)} {r : ℝ≥0}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Config E} {Z : Ω → I → ℝ}
variable {d} [Countable I]

open Rain

theorem Reads.chain {D : ℝ≥0 → (I → ℝ) → Config E} (k : d.Reads t P D)
    (hp : ∀ r, 0 < r → Poisson η r (P r)) (h : d.Hierarchy t l) :
    Chain P (seeds I) (fun i => D i.val) := by
  refine ⟨fun i => (k _ i.property).first,?_⟩
  intro S r b hr hs le
  have a : r.val < b.val := le
  have q := tsub_pos_of_lt a
  have := (hp _ q).prob
  obtain ⟨U,W,Y,u,w,e,l⟩ := k.increment hp h r.property q
  rw [add_tsub_cancel_of_le a.le] at l
  have m (i : Rate) : Measurable (D i.val) := (k _ i.property).first.measurable
  have p : MeasurePreserving (past (fun i => D i.val) S) (seeds I)
      ((seeds I).map (past (fun i => D i.val) S)) := ⟨past_meas m S,rfl⟩
  exact via_extension (U := U) (Y := Y) m hr ((p.prod (MeasurePreserving.id _)).comp u)
    w (fun i hi => e _ i.property (hs i hi)) l

end CellsData

end UniversalPoisson.Tree
