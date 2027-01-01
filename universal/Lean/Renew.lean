module

public import AppendFits

@[expose] public section

/-! # A finite fresh increment can be coupled to every recovered earlier time -/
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

def Reads (d : CellsData η A) (t : I → T) (P : ℝ≥0 → Measure (Config E))
    (D : ℝ≥0 → (I → ℝ) → Config E) :=
  ∀ r, 0 < r → d.Realizes t (P r) (seeds I) (D r) id

theorem exists_reads (hp : ∀ r, 0 < r → Poisson η r (P r)) (h : d.Hierarchy t l) :
    ∃ D, d.Reads t P D := by
  have a (r : ℝ≥0) : ∃ D, 0 < r → d.Realizes t (P r) (seeds I) D id := by
    by_cases b : 0 < r
    · have f := d.realization (hp _ b) h.nested
      obtain ⟨g,hg,_,hg'⟩ := (d.hierarchy_iso hp h b).symmetric
      have k := f.pull hg.mp
      refine ⟨Prod.fst ∘ g,fun _ => ⟨k.first,MeasurePreserving.id _,?_⟩⟩
      filter_upwards [hg',k.fits] with w hw hk
      change d.Fits t (g w).1 (d.write t (g w)) at hk
      rw [hw] at hk
      exact hk
    · exact ⟨fun _ => ofCloud ∅,fun a => (b a).elim⟩
  choose D hD using a
  exact ⟨D,hD⟩

theorem Reads.renew {D : ℝ≥0 → (I → ℝ) → Config E} (k : d.Reads t P D)
    (hp : ∀ r, 0 < r → Poisson η r (P r)) (h : d.Hierarchy t l) (hr : 0 < r) :
    let M := (P r).prod (seeds I)
    ∃ U V W : Config E × (I → ℝ) → I → ℝ,
      MeasurePreserving (fun z => (U z,V z)) M ((seeds I).prod (seeds I)) ∧
      MeasurePreserving W M (seeds I) ∧
      ∀ᵐ z ∂M, Appended A t (D r (U z)) (U z) (V z) (W z) := by
  have := (hp _ hr).prob
  let F := d.protocol.put ∘ t
  let M := (P r).prod (seeds I)
  let R := seeds I
  let B : Config E × (I → ℝ) → (Config E × (I → ℝ)) × (I → ℝ) :=
    fun z => ((z.1,(openPair z.2).1),(openPair z.2).2)
  have b : MeasurePreserving B M (M.prod R) :=
    (IsoAt.unassoc _ _ _).mp.comp ((MeasurePreserving.id (P r)).prod (openPair_iso I).mp)
  let C := Prod.fst ∘ B
  let U := d.write t ∘ C
  let V := Prod.snd ∘ B
  let W := allRecords (continued (A ∘ t) F)
  have g := d.realization (hp _ hr) h.nested
  have uv : MeasurePreserving (fun z => (U z,V z)) M (R.prod R) :=
    (g.field_mp.prod (MeasurePreserving.id R)).comp b
  have a := d.protocol.forest (hp _ hr) (d.layout h.nested)
  have w := a.continue_at (hp _ hr) (d.layout h.nested).related
  refine ⟨U,V,W,uv,⟨w.allRecords_meas,w.iid (hp _ hr)⟩,?_⟩
  have q : MeasurePreserving C M M := measurePreserving_fst.comp b
  have e : ∀ᵐ z ∂M, D r (U z) = z.1 :=
    ((k r hr).pull (measurePreserving_fst.comp uv)).unique (g.pull q) hp h hr
  filter_upwards [e,a.continued_word (hp _ hr)] with z hz ha
  rw [hz]
  exact ha

end CellsData

end UniversalPoisson.Tree
