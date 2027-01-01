module

public import Realizes

@[expose] public section

/-! # Node data give all cascade equalities, on any probability space -/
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
variable {d}

theorem Realizes.joint [Countable I] {p : Measure (Config E)} (u : d.Realizes t p μ X Z)
    (hp : Poisson η r p) :
    d.Realizes t p (μ.map fun o => (X o,Z o)) Prod.fst Prod.snd := by
  have m := u.first.measurable.prodMk u.field_mp.measurable
  refine ⟨⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · rw [Measure.map_map measurable_fst m]
    exact u.first.map_eq
  · rw [Measure.map_map measurable_snd m]
    exact u.field_mp.map_eq
  · apply ae_all_iff.mpr
    intro i
    have mc := hp.mcount _ (d.cells.cell (t i)) (d.bdd _)
    have mi : Measurable (fun z : Config E × (I → ℝ) =>
        d.protocol.inverseData (t i) (count (A (t i)) z.1) (z.2 i)) :=
      d.datum_meas.comp (measurable_const.prodMk ((readLeaf_meas d.sampler).comp
        (((mc.comp measurable_fst).prodMk measurable_const).prodMk
          (word_meas.comp ((measurable_pi_apply i).comp measurable_snd)))))
    have mj : Measurable (fun z : Config E × (I → ℝ) => d.datum (t i,cut (A (t i)) z.1)) :=
      d.datum_meas.comp (measurable_const.prodMk ((measurable_cut (d.cells.cell _)).comp measurable_fst))
    exact (ae_map_iff m.aemeasurable (measurableSet_eq_fun mi mj)).mpr (u.fits.mono fun _ a => a i)

theorem Realizes.pull {p : Measure (Config E)} (u : d.Realizes t p μ X Z)
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {f : Ω' → Ω}
    (mf : MeasurePreserving f ν μ) : d.Realizes t p ν (X ∘ f) (Z ∘ f) :=
  ⟨u.first.comp mf,u.field_mp.comp mf,mf.quasiMeasurePreserving.ae u.fits⟩

theorem Realizes.cascade {p : Measure (Config E)} (u : d.Realizes t p μ X Z)
    {a : ℕ → I} {j : ℕ → ℕ} (q : d.Path t a j) :
    ∀ᵐ z ∂μ, ∀ k, Tree.cascade (d.steps t a j (Z z)) k (count (A (t (a k))) (X z)) =
        count (A (t (a 0))) (X z) := by
  filter_upwards [u.fits] with z hz
  apply cascade_actual (N := fun k => count (A (t (a k))) (X z))
  intro k
  have he := d.descend_exact (q.branch k) (hz (a (k+1))) (j k)
  rw [q.edge] at he
  exact he

end CellsData

end UniversalPoisson.Tree
