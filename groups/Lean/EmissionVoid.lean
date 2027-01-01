module

public import Emission

@[expose] public section

/-!
# Borel assembly of the emitted positions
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

open PoissonGroups.Labels (Draw)
variable {I : Type*} {w : I → ℝ} {v : ℝ≥0} (d : Draw w v) (i : I)
    (u : Source E) (f : Cloud E → Cloud E)


variable {f} (sub : ∀ c, f c ⊆ c)

lemma output_void {U : Set (E × ℝ)} :
    p.output d i u sub X ∈ miss U ↔
      (∀ z ∈ (p.exterior X).pts, (z,p.coin u X z) ∉ d.pull i U) ∧
      ∀ q ∈ (p.sites X).pts, ∀ y ∈ (p.piece u f X q).pts,
        (chart (F := F) X q y.1,y.2) ∉ U := by
  rw [in_miss,eq_empty_iff_forall_notMem]
  constructor
  · intro h
    constructor
    · rintro z hz ⟨hi,m⟩
      exact h (z,d.mark (p.coin u X z)) ⟨Or.inl ⟨hz,hi,rfl⟩,m⟩
    intro q hq y hy hyu
    refine h (chart (F := F) X q y.1,y.2) ⟨Or.inr ⟨q,(p.is_site _ _).mp hq,?_⟩,hyu⟩
    simpa only [IsometryEquiv.symm_apply_apply,Prod.mk.eta] using hy
  rintro ⟨a,b⟩ ⟨z,m⟩ ⟨h,hU⟩
  change p.emits d i u f X z m at h
  rcases h with ⟨hz,he,rfl⟩|⟨q,hq,hy⟩
  · exact a _ hz ⟨he,hU⟩
  apply b q ((p.is_site _ _).mpr hq) _ hy
  simpa only [IsometryEquiv.apply_symm_apply] using hU

lemma output_meas (mf : Measurable f) : Measurable (p.output d i u sub) := by
  apply measurable_generateFrom (s := generators (E × ℝ))
  rintro _ ⟨U,m,_,rfl⟩
  have me := Config.point_exists (P := fun e : Config E × E =>
    (e.2,p.coin u e.1 e.2) ∈ d.pull i U) p.exterior_meas
    ((d.pull_meas i m).preimage (measurable_snd.prodMk
      (unpack_mp.measurable.fst.comp (p.supply_meas u measurable_fst measurable_snd))))
  have mi := Config.point_exists (P := fun t : (Config E × E) × (E × ℝ) =>
    (chart (F := F) t.1.1 t.1.2 t.2.1,t.2.2) ∈ U)
    (measurable_ofCloud.comp (p.piece_meas u mf measurable_fst measurable_snd))
    (m.preimage ((forward_meas F measurable_fst.fst measurable_fst.snd
      measurable_snd.fst).prodMk measurable_snd.snd))
  have mh := Config.point_exists (P := fun e : Config E × E =>
    ∃ y ∈ (p.piece u f e.1 e.2).pts, (chart (F := F) e.1 e.2 y.1,y.2) ∈ U)
    p.sites_meas mi
  convert me.compl.inter mh.compl using 1
  ext X
  simp only [mem_preimage,p.output_void d i u sub,mem_inter_iff,mem_compl_iff,
    mem_ofPred_eq,not_exists,not_and]

lemma output_checked (h : X ∈ p.plentiful) {U : Set (E × ℝ)} :
    p.output d i u sub X ∈ miss U ↔ p.score u f X ∈ p.checked d i U := by
  rw [p.output_void]
  have out (z : E) (hz : z ∈ (p.exterior X).pts) :
      coins (p.sequence u X) (position S.o (p.exterior X) z) = p.coin u X z := by
    rw [coins,p.sequence_at u hz]
    rfl
  have inr (j : ℕ) : p.chartAt j (p.exterior X) = p.chartAt j X :=
    p.chartAt_stable h (p.edits_exterior X) j
  unfold checked score
  simp only [mem_ofPred_eq,inr]
  apply and_congr
  · unfold passes
    exact forall_congr' fun z => forall_congr' fun hz => by rw [← out _ hz]
  constructor
  · exact fun a j => a _ ((p.is_site _ _).mpr (p.is_selected h j))
  intro a q hq
  have k := a (p.rank X q)
  unfold chartAt at k
  rwa [p.anchor_rank hq] at k

end Layout
end Homogeneous
