module

public import Sew
public import FiberIso

@[expose] public section

/-! # Appending after a random count while keeping the count independent -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config Forest

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N : X → ℕ} {F : X × ℝ → ℝ}

def twain (N : X → ℕ) (F : X × ℝ → ℝ) (z : X × ℝ) : ℕ × ℝ × ℝ :=
  let q := pairCode.sample () z.2
  (N z.1,F (z.1,q.1),q.2)

def expanded (N : X → ℕ) (F : X × ℝ → ℝ) := uncurry sew ∘ twain N F

theorem twain_mp (mn : Measurable N) (mf : Measurable F)
    (h : (μ.prod unitLaw).map (fun z => (N z.1,F z)) = (μ.map N).prod unitLaw) :
    MeasurePreserving (twain N F) (μ.prod unitLaw) ((μ.map N).prod (unitLaw.prod unitLaw)) := by
  have b : MeasurePreserving (pairCode.sample ()) unitLaw (unitLaw.prod unitLaw) :=
    ⟨pairCode.sample_meas _,pairCode.law _⟩
  have a : MeasurePreserving (fun z => (N z.1,F z)) (μ.prod unitLaw)
      ((μ.map N).prod unitLaw) := ⟨(mn.comp measurable_fst).prodMk mf,h⟩
  have : IsProbabilityMeasure (μ.map N) := by
    constructor
    rw [Measure.map_apply mn MeasurableSet.univ,preimage_univ,measure_univ]
  exact (IsoAt.assoc _ _ _).mp.comp ((a.prod (MeasurePreserving.id unitLaw)).comp
    ((IsoAt.unassoc _ _ _).mp.comp ((MeasurePreserving.id μ).prod b)))

theorem expanded_fresh (mn : Measurable N) (mf : Measurable F)
    (h : (μ.prod unitLaw).map (fun z => (N z.1,F z)) = (μ.map N).prod unitLaw) :
    MeasurePreserving (fun z => (N z.1,expanded N F z))
      (μ.prod unitLaw) ((μ.map N).prod unitLaw) := by
  have : IsProbabilityMeasure (μ.map N) := by
    constructor
    rw [Measure.map_apply mn MeasurableSet.univ,preimage_univ,measure_univ]
  exact (keeping sew_meas (Eventually.of_forall sew_mp)).comp (twain_mp mn mf h)

theorem expanded_word (mn : Measurable N) (mf : Measurable F)
    (h : (μ.prod unitLaw).map (fun z => (N z.1,F z)) = (μ.map N).prod unitLaw) :
    ∀ᵐ z ∂μ.prod unitLaw, word (expanded N F z) =
      append (N z.1) (word (F (z.1,(pairCode.sample () z.2).1)),word (pairCode.sample () z.2).2) := by
  have : IsProbabilityMeasure (μ.map N) := by
    constructor
    rw [Measure.map_apply mn MeasurableSet.univ,preimage_univ,measure_univ]
  have e : ∀ᵐ z ∂(μ.map N).prod (unitLaw.prod unitLaw), ∀ n, word (sew n z.2) =
      append n (word z.2.1,word z.2.2) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr sew_word)
  exact ((twain_mp mn mf h).quasiMeasurePreserving.ae e).mono fun _ k => k _

end UniversalPoisson.Tree
