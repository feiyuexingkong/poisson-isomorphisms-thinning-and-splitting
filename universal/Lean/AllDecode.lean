module

public import AbsStep

@[expose] public section

/-! # Decoding every node from the actual count and the stored record -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

abbrev Lot (d : ℕ) := Node d × Process d × ℝ

def decodes (n : Node d) (a : Process d) (u : ℝ) : Prop :=
  let D := Levels.cells d
  D.protocol.inverseData n (count (area n) a) (D.protocol.put n (a,u)) =
    D.datum (n,cut (area n) a)

theorem decodes_meas : MeasurableSet {p : Lot d | decodes p.1 p.2.1 p.2.2} := by
  let D := Levels.cells d
  have how : Measurable (fun z : Lot d => D.protocol.put z.1 z.2) := D.protocol.put_meas
  have ma : MeasurableSet {q : Lot d × Space d | q.2 ∈ area q.1.1} :=
    area_meas.preimage (measurable_fst.fst.prodMk measurable_snd)
  have mn : Measurable (fun z : Lot d => count (area z.1) z.2.1) :=
    Config.variable_count (A := fun z : Lot d => area z.1) measurable_snd.fst ma
      (fun z => area_bdd z.1)
  have mc : Measurable (fun z : Lot d => cut (area z.1) z.2.1) :=
    Config.variable_cut (A := fun z : Lot d => area z.1) measurable_snd.fst ma
  have left : Measurable (fun z : Lot d =>
      D.protocol.inverseData z.1 (count (area z.1) z.2.1) (D.protocol.put z.1 z.2)) :=
    (readNode_meas D.protocol.sampler D.datum D.datum_meas).comp
      ((mn.prodMk measurable_fst).prodMk (word_meas.comp how))
  exact measurableSet_eq_fun left (D.datum_meas.comp (measurable_fst.prodMk mc))

theorem almost_decodes (P : Poisson volume r μ) (ρ : Measure (Node d)) :
    ∀ᵐ p ∂ρ.prod (μ.prod unitLaw), decodes p.1 p.2.1 p.2.2 := by
  have := P.prob
  exact (Measure.ae_prod_iff_ae_ae decodes_meas).mpr (Eventually.of_forall fun n =>
    ((Levels.cells d).protocol.back n P).mono fun _ l => l.1)

theorem all_decode (P : Poisson volume r μ) {t : CodeTable d} (m : Measurable t)
    (ρ : Measure (State d)) [IsProbabilityMeasure ρ] :
    ∀ᵐ p ∂ρ.prod (μ.prod (seeds Idx)), ∀ i,
      decodes (t p.1 i) p.2.1 (p.2.2 i) := by
  have := P.prob
  apply ae_all_iff.mpr
  intro i
  have a : MeasurePreserving (fun w => t w i) ρ (ρ.map (fun w => t w i)) :=
    ⟨(measurable_pi_apply i).comp m,rfl⟩
  have b : MeasurePreserving (fun u : Idx → ℝ => u i) (seeds Idx) unitLaw :=
    measurePreserving_eval_infinitePi _ _
  exact (a.prod ((MeasurePreserving.id μ).prod b)).quasiMeasurePreserving.ae
    (almost_decodes P _)

end UniversalPoisson.Local
