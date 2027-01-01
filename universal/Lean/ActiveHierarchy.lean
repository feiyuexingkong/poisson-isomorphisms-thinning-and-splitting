module

public import RandomHierarchy
public import SeedHeight

@[expose] public section

/-!
# Active sites of a random hierarchy

The index set may contain a random collection of unused coordinates.
They pass through unchanged. No ordering of that collection is required.
-/
open MeasureTheory Set Function Filter ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace UniversalPoisson.Tree.CellsData
open Codes Config Forest

variable {T E I H : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]
    {η : Measure E} [SFinite η] [NullSingletonClass η] {A : T → Set E}
    (d : CellsData η A) [MeasurableSpace H]
open scoped Classical

def onActive (S : Set I) (t : I → T) (p : Config E × (I → ℝ)) (i : I) : ℝ :=
  if i ∈ S then d.protocol.put (t i) (p.1,p.2 i) else p.2 i

theorem onActive_meas {S : H → Set I} {t : H → I → T}
    (ms : ∀ i, MeasurableSet {h | i ∈ S h}) (mt : Measurable t) :
    Measurable (fun z : H × Config E × (I → ℝ) => d.onActive (S z.1) (t z.1) z.2) := by
  apply measurable_pi_iff.mpr
  intro i
  have mi : MeasurableSet {z : H × Config E × (I → ℝ) | i ∈ S z.1} :=
    (ms i).preimage measurable_fst
  exact Measurable.ite mi ((measurable_pi_apply i).comp (d.recordAt_meas mt))
    ((measurable_pi_apply i).comp measurable_snd.snd)

variable [Countable I] {P : ℝ≥0 → Measure (Config E)}
    (hp : ∀ r, 0 < r → Poisson η r (P r))

include hp

theorem active_iso {S : Set I} {t : I → T} {l : S → ℕ}
    (h : d.Hierarchy (t ∘ Subtype.val) l) {r : ℝ≥0} (hr : 0 < r) :
    IsoAt ((P r).prod (seeds I)) (seeds I) (d.onActive S t) := by
  have := (hp r hr).prob
  apply with_passive S _ (d.hierarchy_iso hp h hr)
  · exact fun _ i => ite_eq_left i.property
  · exact fun _ _ hi => ite_eq_right hi

theorem active_random {S : H → Set I} {t : H → I → T}
    {ν : Measure H} [IsProbabilityMeasure ν]
    (ms : ∀ i, MeasurableSet {h | i ∈ S h}) (mt : Measurable t)
    (h : ∀ᵐ w ∂ν, ∃ l : S w → ℕ, d.Hierarchy (t w ∘ Subtype.val) l)
    {r : ℝ≥0} (hr : 0 < r) :
    IsoAt (ν.prod ((P r).prod (seeds I))) (ν.prod (seeds I))
      (keepFirst fun z => d.onActive (S z.1) (t z.1) z.2) := by
  have : Nonempty (Config E) := ⟨ofCloud ∅⟩
  have := (hp r hr).prob
  apply keep_iso (d.onActive_meas ms mt)
  filter_upwards [h] with w hw
  obtain ⟨l,hl⟩ := hw
  exact d.active_iso hp hl hr

end UniversalPoisson.Tree.CellsData
