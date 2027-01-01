module

public import Renew

@[expose] public section

/-! # A fresh Poisson increment preserves all the previously observed configurations -/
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
variable {d} [Countable I] {s : ℝ≥0}

theorem Reads.increment {D : ℝ≥0 → (I → ℝ) → Config E} (k : d.Reads t P D)
    (hp : ∀ r, 0 < r → Poisson η r (P r)) (h : d.Hierarchy t l) (hr : 0 < r) (hs : 0 < s) :
    let M := (P r).prod (seeds I)
    ∃ (U W : Config E × (I → ℝ) → I → ℝ) (Y : Config E × (I → ℝ) → Config E),
      MeasurePreserving (fun z => (U z,Y z)) M ((seeds I).prod (P s)) ∧
      MeasurePreserving W M (seeds I) ∧
      (∀ b, 0 < b → b ≤ r → D b ∘ W =ᵐ[M] D b ∘ U) ∧
      D (r+s) ∘ W =ᵐ[M] fun z => Config.join (D r (U z),Y z) := by
  have := (hp r hr).prob
  have := (hp s hs).prob
  let M := (P r).prod (seeds I)
  obtain ⟨U,V,W,uv,w,e⟩ := k.renew hp h hr
  have u : MeasurePreserving U M (seeds I) := measurePreserving_fst.comp uv
  have v : MeasurePreserving V M (seeds I) := measurePreserving_snd.comp uv
  have f := (k r hr).pull u
  have g := (k s hs).pull v
  have law : MeasurePreserving (fun z => (D r (U z),D s (V z))) M ((P r).prod (P s)) :=
    ((k r hr).first.prod (k s hs).first).comp uv
  refine ⟨U,W,D s ∘ V,((MeasurePreserving.id _).prod (k s hs).first).comp uv,w,?_,?_⟩
  · intro b hb le
    have a := (k b hb).pull u
    have m : d.Realizes t (P b) M (D b ∘ U) W := by
      refine ⟨a.first,w,?_⟩
      filter_upwards [a.fits,e,a.counts_le f hp h hb le] with z hz he hl
      exact hz.early he hl
    exact ((k b hb).pull w).unique m hp h hb
  · have m : d.Realizes t (P (r+s)) M (fun z => Config.join (D r (U z),D s (V z))) W := by
      refine ⟨(join_mp hp hr hs).comp law,w,?_⟩
      have clean := clean_ae (d := d) (t := t)
      filter_upwards [f.fits,g.fits,law.quasiMeasurePreserving.ae
        (independent_separated (hp s hs)),e,u.quasiMeasurePreserving.ae clean,
        v.quasiMeasurePreserving.ae clean,w.quasiMeasurePreserving.ae clean]
        with z h1 h2 h3 he hu hv hw
      exact Fits.total h1 h2 h3 he hu hv hw
    exact ((k _ (add_pos hr hs)).pull w).unique m hp h (add_pos hr hs)

end CellsData

end UniversalPoisson.Tree
