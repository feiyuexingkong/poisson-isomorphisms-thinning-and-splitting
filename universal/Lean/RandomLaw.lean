module

public import ActiveLaw
public import LiftGrid

@[expose] public section

/-! # The entire observed path has a law independent of the random hierarchy -/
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

def randomRecord (S : H → Set I) (t : H → I → T) (z : H × Config E × (I → ℝ)) :=
  d.onActive (S z.1) (t z.1) z.2

def ReadsRandom (S : H → Set I) (t : H → I → T) (ν : Measure H) (P : ℝ≥0 → Measure (Config E))
    (D : Rate → H × (I → ℝ) → Config E) :=
  ∀ i : Rate, Measurable (D i) ∧
    ∀ᵐ z ∂ν.prod ((P i.val).prod (seeds I)), D i (keepFirst (d.randomRecord S t) z) = z.2.1

theorem random_inverse (hp : ∀ r, 0 < r → Poisson η r (P r))
    (ms : ∀ i, MeasurableSet {h | i ∈ S h}) (mt : Measurable t)
    (h : ∀ᵐ w ∂ν, ∃ l : S w → ℕ, d.Hierarchy (t w ∘ Subtype.val) l) :
    ∃ D, d.ReadsRandom S t ν P D := by
  have g (i : Rate) : ∃ f : H × (I → ℝ) → Config E, Measurable f ∧
      ∀ᵐ z ∂ν.prod ((P i.val).prod (seeds I)), f (keepFirst (d.randomRecord S t) z) = z.2.1 := by
    obtain ⟨G,m,e⟩ := (d.active_random hp ms mt h i.property).inverse
    exact ⟨fun z => (G z).2.1,m.snd.fst,e.mono fun _ a => congrArg (fun p => p.2.1) a⟩
  choose f a using g
  exact ⟨f,a⟩

variable {d}

theorem ReadsRandom.law {D : Rate → H × (I → ℝ) → Config E}
    (a : d.ReadsRandom S t ν P D) (hp : ∀ r, 0 < r → Poisson η r (P r))
    (h : ∀ᵐ w ∂ν, ∃ l : S w → ℕ, d.Hierarchy (t w ∘ Subtype.val) l)
    (q : Poisson (base η) 1 ρ) {J : Type*} [Countable J] (b : J → Rate) :
    MeasurePreserving (keepFirst fun w i => D (b i) w) (ν.prod (seeds I))
      (ν.prod (ρ.map fun x i => projection (b i) x)) := by
  have := q.prob
  have m : Measurable (fun x : Config (E × ℝ) => fun i => projection (b i) x) :=
    Measurable.of_eval fun _ => slab_meas _ _
  have := (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr q.prob
  have e (i : J) : ∀ᵐ w ∂ν, ∀ᵐ z ∂(P (b i).val).prod (seeds I),
      D (b i) (w,d.onActive (S w) (t w) z) = z.1 := by
    have := (hp _ (b i).property).prob
    exact Measure.ae_ae_of_ae_prod (a (b i)).2
  apply keeping (Measurable.of_eval fun i => (a (b i)).1)
  filter_upwards [h,ae_all_iff.mpr e] with w hw he
  obtain ⟨l,hl⟩ := hw
  exact active_law (g := fun i z => D (b i) (w,z)) b hp hl q
    (fun i => (a (b i)).1.comp measurable_prodMk_left) he

end CellsData

end UniversalPoisson.Tree
