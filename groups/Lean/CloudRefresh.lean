module

public import CompleteRecord

@[expose] public section

/-!
# Renewing all selected singletons preserves the entire Poisson process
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


open PoissonGroups.Binary (coords zip_mp seeds)

def shuffle (x : Config E × (ℕ → ℝ)) := p.changeAll x.1 (x.2 ∘ p.rank x.1)

lemma shuffle_meas : Measurable p.shuffle :=
  p.change_meas (T := Config E × (ℕ → ℝ)) (f := Prod.fst)
    (u := fun x => x.2 ∘ p.rank x.1) measurable_fst
    (read_meas (g := fun t : (Config E × (ℕ → ℝ)) × E => t.1.2)
      (k := fun t => p.rank t.1.1 t.2) measurable_fst.snd
      (p.rank_meas measurable_fst.fst measurable_snd))

lemma shuffle_record (h : X ∈ p.plentiful) (u : ℕ → ℝ) :
    p.record (p.shuffle (X,u)) = (p.exterior X,fun i =>
      renew p.sourcePoint (p.observations X i,u i)) := by
  have : Nonempty E := ⟨p.w⟩
  refine Prod.ext (p.exterior_stable (p.change_edits _ _)) (funext fun i => ?_)
  have a : p.anchor i (p.shuffle (X,u)) = p.anchor i X := by
    unfold anchor shuffle
    rw [p.sites_stable (p.change_edits _ _)]
  have b : p.rank X (p.anchor i X) = i := (numbered_good S.o h i).2
  change p.box (p.shuffle (X,u)) (p.anchor i (p.shuffle (X,u))) = _
  rw [a,shuffle,p.change_box (p.is_selected h i),comp_apply,b]
  rfl

theorem shuffle_mp {μ : Measure (Config E)} {a : ℝ≥0} (P : Poisson η a μ)
    (h : ∀ᵐ X ∂μ, X ∈ p.plentiful) :
    MeasurePreserving p.shuffle (μ.prod (seeds ℕ)) μ := by
  have := P.prob
  have := (Measure.isProbabilityMeasure_map_iff p.exterior_meas.aemeasurable).mpr P.prob
  let κ := process p.refLaw (p.mass a)
  have : IsProbabilityMeasure κ := process_probability p.refLaw (p.mass_nonneg a.coe_nonneg)
  let δ := μ.map p.exterior
  have obs : MeasurePreserving p.record μ (δ.prod (Series κ)) := p.observation_law P h
  have mid := (measurePreserving_prodAssoc δ (Series κ) (seeds ℕ)).comp
      (obs.prod (MeasurePreserving.id (seeds ℕ)))
  have last := (coords (I := ℕ) fun _ => renew_mp p.source_mp (p.mass a)).comp
    (zip_mp ℕ κ unitLaw)
  have m := ((MeasurePreserving.id δ).prod last).comp mid
  have k : MeasurePreserving (p.record ∘ p.shuffle) (μ.prod (seeds ℕ))
      (δ.prod (Series κ)) := by
    apply m.congr (p.record_meas.comp p.shuffle_meas)
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae h] with x hx
    exact (p.shuffle_record hx x.2).symm
  refine ⟨p.shuffle_meas,p.record_embedding.map_injective ?_⟩
  rw [Measure.map_map p.record_meas p.shuffle_meas,k.map_eq,obs.map_eq]


end Layout
end Homogeneous
