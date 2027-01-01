module

public import InvariantCells

@[expose] public section

/-!
# The substitution is Borel and the complete exterior record separates configurations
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


def record (X : Config E) := (p.exterior X,p.observations X)

lemma record_meas : Measurable p.record :=
  p.exterior_meas.prodMk (Measurable.of_eval fun i =>
    p.box_meas measurable_id (p.anchor_meas i))

lemma record_injective : Injective p.record := by
  intro X Y e
  have ext : p.exterior X = p.exterior Y := congrArg Prod.fst e
  have obs : p.observations X = p.observations Y := congrArg Prod.snd e
  have mem : p.Edits X Y := by
    intro z hz
    have g : z ∈ p.openArea Y := by
      rw [← p.area_stable (p.edits_exterior Y),← ext,p.area_stable (p.edits_exterior X)]
      exact hz
    simpa only [exterior,cut,mem_inter_iff,hz,g,and_true] using Set.ext_iff.mp
      (congrArg Config.pts ext) z
  apply Config.ext
  ext z
  by_cases h : z ∈ p.openArea X
  · exact mem z h
  unfold openArea at h
  simp only [mem_ofPred_eq,not_forall,not_not] at h
  obtain ⟨q,hq,hz⟩ := h
  have ch := p.chart_agree (p.unchanged mem (Or.inl hq.1.1))
  have yh : z ∈ p.hole Y q := by
    rwa [← p.region_eq,← ch,p.region_eq]
  have qr := (p.is_site X q).mpr hq
  have yr := (p.is_site Y q).mpr ((p.selected_stable mem).mp hq)
  have rr : p.rank X q = p.rank Y q := by rw [rank,rank,p.sites_stable mem]
  have eq : p.box X q = p.box Y q := by
    rw [← p.observation_rank qr,obs,rr,p.observation_rank yr]
  have yz := p.read_at Y q z
  have xz := p.read_at X q z
  rw [and_iff_left hz,ch,eq] at xz
  rw [and_iff_left yh] at yz
  exact xz.symm.trans yz

lemma record_embedding : MeasurableEmbedding p.record := by
  have : Nonempty E := ⟨p.w⟩
  have : StandardBorelSpace (Cloud E) := inferInstance
  have : StandardBorelSpace (Config E) := inferInstance
  have : StandardBorelSpace (ℕ → Cloud E) := inferInstance
  have : StandardBorelSpace (Config E × (ℕ → Cloud E)) := inferInstance
  exact p.record_meas.measurableEmbedding p.record_injective

variable {T : Type*} [MeasurableSpace T] {f : T → Config E} {u : T → E → ℝ}

lemma fixed_meas {g : T → E} (mf : Measurable f) (mg : Measurable g) :
    MeasurableSet {t | g t ∈ p.fixed (f t)} := by
  have h : Measurable (fun a : T × E => dist (g a.1) (p.center (f a.1) a.2)) :=
    (mg.comp measurable_fst).dist (p.center_meas (mf.comp measurable_fst) measurable_snd)
  have m := Config.point_exists (P := fun a : T × E => g a.1 ∈ p.hole (f a.1) a.2)
    (p.active_meas.comp mf) (measurableSet_le h measurable_const)
  convert m.compl using 1
  ext t
  simp [fixed]

variable [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]

lemma change_meas (mf : Measurable f) (mu : Measurable (uncurry u)) :
    Measurable (fun t => p.changeAll (f t) (u t)) := by
  have m : Measurable (fun t => cut (p.fixed (f t)) (f t)) :=
    Config.variable_cut (A := p.fixed ∘ f) mf
      (p.fixed_meas (mf.comp measurable_fst) measurable_snd)
  have b : Measurable (fun a : T × E => p.locate (f a.1) (u a.1) a.2) :=
    forward_meas F (mf.comp measurable_fst) measurable_snd (p.source_meas.comp mu)
  apply measurable_generateFrom (s := generators E)
  rintro _ ⟨K,mk,bk,rfl⟩
  have r := Config.point_exists (P := fun a : T × E => p.locate (f a.1) (u a.1) a.2 ∈ K)
    (p.active_meas.comp mf) (b mk)
  convert (m (measurable_miss mk bk)).inter r.compl using 1
  ext t
  simp only [mem_preimage,missing,mem_inter_iff,mem_compl_iff,mem_ofPred_eq,changeAll,
    cut,mem_union,mem_image]
  grind


end Layout
end Homogeneous
