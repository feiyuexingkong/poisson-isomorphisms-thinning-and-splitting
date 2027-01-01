module

public import CellProtocol
public import FrameRecord

@[expose] public section

/-!
# Specialization to leaf configurations and branch counts

The two kinds of nodes share a measurable space of observations. Child
slots may be padded by empty sets. No multinomial mass formula and no
ordering of the input configuration are needed.
-/
open MeasureTheory Set Function ProbabilityTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config

variable {T I E : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]
    {η : Measure E} [SFinite η] [NullSingletonClass η] {A : T → Set E}

structure CellsData (η : Measure E) (A : T → Set E) where
  cells : Cells η A
  bdd : ∀ t, IsBounded (A t)
  leaves : Set T
  leaf_meas : MeasurableSet leaves
  slots : T → ℕ → Set E
  graph : ∀ j, MeasurableSet {p : T × E | p.2 ∈ slots p.1 j}
  sub : ∀ t j, slots t j ⊆ A t
  sampler : Code T E (fun t => normalized η (A t))
  frame : T → Config E → Config E
  frame_meas : Measurable (uncurry frame)
  injective : ∀ t, Injective (frame t)

namespace CellsData
variable (d : CellsData η A)
open scoped Classical

abbrev Values (E : Type*) [MetricSpace E] := Config E × (ℕ → ℕ)

def datum (z : T × Config E) : Values E :=
  if z.1 ∈ d.leaves then (z.2,0)
  else (ofCloud ∅,fun j => count (d.slots z.1 j) z.2)

omit [SFinite η] [NullSingletonClass η] in
theorem datum_meas : Measurable d.datum := by
  apply Measurable.ite (d.leaf_meas.preimage measurable_fst)
  · exact measurable_snd.prodMk measurable_const
  · refine measurable_const.prodMk (Measurable.of_eval fun j => ?_)
    exact Config.variable_count (A := fun z : T × Config E => d.slots z.1 j)
      measurable_snd ((d.graph j).preimage (measurable_fst.fst.prodMk measurable_snd))
      (fun p => (d.bdd p.1).subset (d.sub p.1 j))

def chart (p : ℕ × T) (v : Values E) : Values E := (d.frame p.2 v.1,v.2)

omit [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E]
  [Nonempty E] [SFinite η] [NullSingletonClass η] in
theorem chart_meas : Measurable (uncurry d.chart) :=
  (d.frame_meas.comp (measurable_fst.snd.prodMk measurable_snd.fst)).prodMk measurable_snd.snd

omit [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E]
  [Nonempty E] [SFinite η] [NullSingletonClass η] in
theorem chart_inj (p : ℕ × T) : Injective (d.chart p) :=
  fun _ _ e => by
    have h := congrArg Prod.snd e
    exact Prod.ext (d.injective _ (congrArg Prod.fst e)) h

def protocol : Protocol η A d.datum :=
  ⟨d.cells,d.bdd,d.datum_meas,d.sampler,
    framed d.chart (readNode_meas d.sampler _ d.datum_meas) d.chart_meas d.chart_inj⟩

structure Nested (d : CellsData η A) (t : I → T) (k : I → ℕ) : Prop where
  laminar : ∀ i j, j ≠ i → k i ≤ k j →
    Disjoint (A (t i)) (A (t j)) ∨ (A (t i) ⊆ A (t j) ∧ t j ∉ d.leaves ∧
      ∀ m, Compatible (A (t i)) (d.slots (t j) m))

omit [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E]
  [Nonempty E] [SFinite η] [NullSingletonClass η] in
theorem layout {t : I → T} {k : I → ℕ} (h : d.Nested t k) :
    Protocol.Layout A d.datum t k := by
  constructor
  · intro i j ne le
    exact (h.laminar i j ne le).elim Or.inr (fun h => Or.inl h.1)
  · intro i j ne le x y hn he
    rcases h.laminar i j ne le with hd|⟨_,hj,hc⟩
    · unfold Protocol.data
      rw [subcut_eq he (outside_of_disjoint hd)]
    · have f (m : ℕ) : count (d.slots (t j) m) (cut (A (t j)) x) =
          count (d.slots (t j) m) (cut (A (t j)) y) := by
        rw [cut_count (d.sub _ _),cut_count (d.sub _ _)]
        exact compatible_blind ((d.bdd _).subset (d.sub _ _)) (hc m) x y hn he
      simp only [Protocol.data,datum,ite_eq_right hj]
      exact Prod.ext rfl (funext f)

variable {r : ℝ≥0} {μ : Measure (Config E)} {t : I → T} {k : I → ℕ}

/-- At every rate the same deterministic function of the configuration
and independent seeds produces the full independent record field. -/
theorem records [Countable I] (P : Poisson η r μ) (h : d.Nested t k) :
    let out := Forest.allRecords (d.protocol.put ∘ t)
    (μ.prod (Forest.seeds I)).map out = Forest.seeds I ∧
    ∀ᵐ z ∂μ.prod (Forest.seeds I), ∀ i,
      d.protocol.inverseData (t i) (count (A (t i)) z.1) (out z i) =
        d.datum (t i,cut (A (t i)) z.1) ∧
      d.protocol.recode.seed ((count (A (t i)) z.1,t i),out z i) = z.2 i :=
  d.protocol.simultaneously P (d.layout h)

/-- The original point process and *all* its seeds are sampled only
once. The displayed statement concerns their actual descendant records. -/
theorem records_below {J : Type*} (P : Poisson η r μ) (h : d.Nested t k)
    (u : I) {e : J → I} (he : Injective e) (sub : ∀ j, A (t (e j)) ⊆ A (t u)) :
    (μ.prod (Forest.seeds I)).map (fun z =>
      (count (A (t u)) z.1,Forest.allRecords (d.protocol.put ∘ t) z ∘ e)) =
        (μ.map (count (A (t u)))).prod (Forest.seeds J) :=
  (d.protocol.forest P (d.layout h)).below_count P (d.cells.cell (t u))
    (d.bdd (t u)) he sub

end CellsData
end UniversalPoisson.Tree
