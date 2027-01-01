module

public import ScoreLaw
public import SplitRows

@[expose] public section

/-!
# Testing the assembled marked output by avoidance
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
variable {S : Scene η} {F : FrameFamily S} {r : ℝ}

namespace Layout
variable (p : Layout F r) {X Y : Config E} {q y : E}
variable [BorelSpace E] [ProperSpace E] {A B : Config E} {z : E} {V : Set (Cloud E)}

open UniversalPoisson.Codes (unitLaw)
open PoissonGroups.Binary (seeds unpack unpack_mp tape tape_meas decorate decorate_mp)
open PoissonGroups (avoid avoid_meas process_avoid)


abbrev Outcome (E : Type*) [MetricSpace E] :=
  (Config E × (ℕ → ℝ)) × (ℕ → Cloud (E × ℝ))

def passes (_ : Layout F r) (B : Set (E × ℝ)) (d : Config E × (ℕ → ℝ)) :=
  ∀ z ∈ d.1.pts, (z,d.2 (position S.o d.1 z)) ∉ B

def accepts (B : Set (E × ℝ)) :=
  {d : Outcome E | p.passes B d.1 ∧ ∀ i, ∀ z ∈ (d.2 i).pts,
    (p.chartAt i d.1.1 z.1,z.2) ∉ B}

lemma passes_meas {B : Set (E × ℝ)} (m : MeasurableSet B) :
    MeasurableSet {d | p.passes B d} := by
  have : Nonempty E := ⟨S.o⟩
  have ma : Measurable (fun e : (Config E × (ℕ → ℝ)) × E =>
      (e.2,e.1.2 (position S.o e.1.1 e.2))) :=
    measurable_snd.prodMk (read_meas measurable_fst.snd
      ((position_meas S.o).comp (measurable_fst.fst.prodMk measurable_snd)))
  have k := Config.point_exists (P := fun e : (Config E × (ℕ → ℝ)) × E =>
    (e.2,e.1.2 (position S.o e.1.1 e.2)) ∈ B) measurable_fst (m.preimage ma)
  convert k.compl using 1
  ext d
  simp [passes]

lemma accepts_meas {B : Set (E × ℝ)} (m : MeasurableSet B) :
    MeasurableSet (p.accepts B) := by
  have n (i : ℕ) : MeasurableSet {d : Outcome E |
      ∀ z ∈ (d.2 i).pts, (p.chartAt i d.1.1 z.1,z.2) ∉ B} := by
    have ma : Measurable (fun t : Outcome E × (E × ℝ) =>
      (p.chartAt i t.1.1.1 t.2.1,t.2.2)) :=
      (forward_meas F measurable_fst.fst.fst
        ((p.anchor_meas i).comp measurable_fst.fst.fst) measurable_snd.fst).prodMk
        measurable_snd.snd
    have k := Config.point_exists (P := fun t : Outcome E × (E × ℝ) =>
        (p.chartAt i t.1.1.1 t.2.1,t.2.2) ∈ B)
      (measurable_ofCloud.comp ((measurable_pi_apply i).comp measurable_snd))
      (m.preimage ma)
    convert k.compl using 1
    ext d
    simp [ofCloud]
  convert ((p.passes_meas m).preimage (measurable_fst (β := ℕ → Cloud (E × ℝ)))).inter
    (MeasurableSet.iInter n) using 1
  ext d
  simp [accepts]

def randomScore (d : Config E × (ℕ × ℕ → ℝ)) :=
  ((p.exterior d.1,(seriesFrom d.2).1),
    decorate ℕ (p.observations d.1,(seriesFrom d.2).2))

theorem random_law [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]
    {μ : Measure (Config E)} {v : ℝ≥0} (P : Poisson η v μ)
    (h : ∀ᵐ X ∂μ, X ∈ p.plentiful) :
    MeasurePreserving p.randomScore (μ.prod (seeds (ℕ × ℕ))) (p.scoreLaw μ v) := by
  have := P.prob
  have := (Measure.isProbabilityMeasure_map_iff p.exterior_meas.aemeasurable).mpr P.prob
  have := process_probability p.refLaw (p.mass_nonneg v.coe_nonneg)
  have := process_probability (p.refLaw.prod unitLaw) (p.mass_nonneg v.coe_nonneg)
  have obs : MeasurePreserving (fun X => (p.exterior X,p.observations X)) μ
      ((μ.map p.exterior).prod (Series (process p.refLaw (p.mass v)))) :=
    p.observation_law P h
  have pre := (swap_middle _ _ _ _).comp (obs.prod seriesFrom_mp)
  exact ((MeasurePreserving.id ((μ.map p.exterior).prod (seeds ℕ))).prod
    (decorate_mp p.refLaw ℕ (r := p.mass v))).comp pre

end Layout
end Homogeneous
