module

public import RealizedCascade

@[expose] public section

/-! # Calibration for any joint law with the same Poisson and record marginals -/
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

theorem Realizes.family [Countable I] (u : d.Realizes t (P r) μ X Z)
    (hp : ∀ r, 0 < r → Poisson η r (P r)) (h : d.Nested t l) (hr : 0 < r) :
    ∃ Q : ℝ → Measure (Config E × (I → ℝ)), Q r = μ.map (fun o => (X o,Z o)) ∧
      ∀ x, 0 < x → d.Realizes t (P x.toNNReal) (Q x) Prod.fst Prod.snd := by
  let joint := fun b => ((P b).prod (seeds I)).map (fun o => (o.1,d.write t o))
  refine ⟨fun x => if x = r then μ.map (fun o => (X o,Z o)) else joint x.toNNReal,
    ite_eq_left rfl,?_⟩
  intro x hx
  by_cases e : x = r
  · subst x
    simp only [Real.toNNReal_coe]
    exact u.joint (hp _ hr)
  · simp only [ite_eq_right e]
    have b := hp _ (Real.toNNReal_pos.mpr hx)
    exact (d.realization b h).joint b

variable {a : ℕ → I} {j : ℕ → ℕ}

def testCount (p : d.Path t a j) (r : ℝ) (w : I → ℝ) (k : ℕ) : ℕ :=
  let v := fun n => η.real (A (t (a n)))
  let e := firstLarge v p.grows
  cascade (d.steps t a j w) (e k) ⌊r * v (e k)⌋₊

theorem family_calibrated (hp : ∀ r, 0 < r → Poisson η r (P r))
    (p : d.Path t a j) {Q : ℝ → Measure (Config E × (I → ℝ))}
    (g : ∀ x, 0 < x → d.Realizes t (P x.toNNReal) (Q x) Prod.fst Prod.snd)
    (hr : 0 < r) :
    ∀ᵐ z ∂Q r, ∀ᶠ k in atTop, testCount p r z.2 k = count (A (t (a 0))) z.1 := by
  let v := fun k => η.real (A (t (a k)))
  let e := firstLarge v p.grows
  let c := fun i (z : Config E × (I → ℝ)) => count (A (t i)) z.1
  let b := fun w k => Tree.cascade (d.steps t a j w) (e k)
  have law (x : ℝ) (hx : 0 < x) := hp x.toNNReal (Real.toNNReal_pos.mpr hx)
  have mc (i : I) : Measurable (c i) :=
    ((hp r hr).mcount _ (d.cells.cell _) (d.bdd _)).comp measurable_fst
  have marginal (x : ℝ) (hx : 0 < x) (i : I) :
      (Q x).map (c i) = poissonMeasure (x.toNNReal * (η (A (t i))).toNNReal) := by
    have mp := (g x hx).first
    rw [← (law x hx).laws _ (d.cells.cell _) (d.bdd _)]
    have hmap := Measure.map_map (μ := Q x) ((law x hx).mcount (A (t i))
      (d.cells.cell _) (d.bdd _)) mp.measurable
    rw [mp.map_eq] at hmap
    exact hmap.symm
  refine calibrated_poisson (P := Q) (N := fun k => c (a (e k))) (F := Prod.snd) (D := b)
    (v := fun k => (η (A (t (a (e k))))).toNNReal)
    (a := (η (A (t (a 0)))).toNNReal) ?_ measurable_snd (mc (a 0)) (fun _ => mc _)
    ?_ (firstLarge_spec p.grows) ?_ (fun x hx => marginal x hx _) (fun x hx _ => marginal x hx _)
    ?_ ?_ (show (0:ℝ) < r from hr)
  · intro x hx
    have := (law x hx).prob
    have a := congrArg (fun p : Measure (Config E) => p univ) (g x hx).first.map_eq
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,measure_univ] at a
    exact ⟨a⟩
  · intro k n
    exact (measurable_pi_apply n).comp
      ((measurable_pi_apply (e k)).comp (cascade_meas.comp d.steps_meas))
  · exact fun x hx y hy =>
      (g x hx).field_mp.map_eq.trans (g y hy).field_mp.map_eq.symm
  · intro x hx
    filter_upwards [(g x hx).cascade p] with z hz
    exact fun k => hz (e k)
  · intro x hx
    filter_upwards [(g x hx).field_mp.quasiMeasurePreserving.ae
      (d.cascade_seed (t := t) (a := a) (j := j))] with z hz
    exact fun k => hz (e k)

end CellsData

end UniversalPoisson.Tree
