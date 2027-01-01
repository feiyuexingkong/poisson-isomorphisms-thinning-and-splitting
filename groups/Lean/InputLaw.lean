module

public import RecoverProduct

@[expose] public section

/-!
# Product laws on the auxiliary probability space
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

open UniversalPoisson.Codes
open ProbabilityTheory
variable [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]

variable [Nonempty E] (ν : Measure (Config E)) [IsProbabilityMeasure ν]

open UniversalPoisson.Tree.Forest (seeds)
variable {μ : Measure (Config E)} {a b : ℝ≥0}


omit [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η] in
lemma recorded_meas : Measurable (p.recorded ν) :=
  p.observer.collect_meas p.charts_meas

omit [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η] in
lemma reads_meas : MeasurableSet {d : Input E | p.Reads ν d} := by
  simp only [Reads,ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have h : Measurable (fun d : Input E => (d.1,p.anchor i d.1)) :=
    measurable_fst.prodMk ((p.anchor_meas i).comp measurable_fst)
  have m : Measurable (fun d : Input E => p.lawAt ν d.1 (p.anchor i d.1)) :=
    (shape_meas ν _ p.view_meas).comp h
  apply measurableSet_eq_fun
  · exact (packed (Config E)).ms.comp (m.prodMk
      ((measurable_pi_apply i).comp (p.recorded_meas ν)))
  exact (p.view_meas.comp (h.prodMk measurable_snd.fst)).prodMk
    ((measurable_pi_apply i).comp measurable_snd.snd)

omit [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η] in
lemma reads_ae (μ : Measure (Config E)) [IsProbabilityMeasure μ] :
    ∀ᵐ d ∂μ.prod (ν.prod (seeds ℕ)), p.Reads ν d := by
  apply (Measure.ae_prod_iff_ae_ae (p.reads_meas ν)).mpr
  exact Eventually.of_forall fun X => p.observer.unpack (μ := ν) (p.chartsAt X)

omit [Nonempty E] in
lemma valid_ae : ∀ᵐ u ∂seeds ℕ, p.ValidSeed u := by
  refine ae_all_iff.mpr fun i => ?_
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => unitLaw) i).quasiMeasurePreserving.ae
    p.source_key

omit [Nonempty E] in
theorem realize_mp (P : Poisson η a μ) (h : ∀ᵐ X ∂μ, p.Regular alone X) :
    MeasurePreserving p.realize (μ.prod (ν.prod (seeds ℕ))) (μ.prod ν) := by
  have := P.prob
  have m := ((IsoAt.identity μ).prod (IsoAt.swap ν (seeds ℕ))).mp
  have n := (IsoAt.unassoc μ (seeds ℕ) ν).mp.comp m
  exact ((p.shuffle_mp P (h.mono fun _ hx => hx.1)).prod (MeasurePreserving.id ν)).comp n

omit [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η] in
theorem recorded_mp [IsProbabilityMeasure μ] (Q : Poisson η b ν)
    (h : ∀ᵐ X ∂μ, p.Regular alone X) :
    MeasurePreserving (keepFirst (p.recorded ν)) (μ.prod (ν.prod (seeds ℕ)))
      (μ.prod (seeds ℕ)) := by
  refine keeping (p.recorded_meas ν) ?_
  filter_upwards [h] with X hx
  exact (p.observer.pack_iso Q (p.partition hx ν)).mp


end Layout
end Homogeneous
