module

public import CellViews

@[expose] public section

/-!
# Reassembling local observations on possibly unbounded cells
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


def insertCells (X : Config E) (W : E → Config E) : Config E where
  pts := {z | ∃ q, p.owner alone X z q ∧ (chart (F := F) X q).symm z ∈ (W q).pts}
  locallyFinite K b := by
    obtain ⟨d,h⟩ := (isBounded_iff_subset_closedBall S.o).mp b
    rcases (p.active X).pts.eq_empty_or_nonempty with e|⟨v,hv⟩
    · refine Set.finite_empty.subset ?_
      rintro z ⟨⟨q,hq,_⟩,_⟩
      exact (Set.notMem_empty q (e.subset hq.1)).elim
    have f := (p.active X).locallyFinite (closedBall S.o (dist v S.o + d + d))
      isBounded_closedBall
    have t := f.biUnion (t := fun q => (carry (chart (F := F) X q) (W q)).pts ∩ K)
      (fun q _ => (carry _ _).locallyFinite K b)
    apply t.subset
    rintro z ⟨⟨q,hq,w⟩,hz⟩
    have le := p.wins_dist hq hv
    have nz := mem_closedBall.mp (h hz)
    have a : dist q S.o ≤ dist v S.o + d + d := by
      linarith [dist_triangle_right q S.o z,dist_triangle_right v z S.o,dist_comm S.o z]
    exact mem_iUnion₂.mpr ⟨q,⟨hq.1,mem_closedBall.mpr a⟩,⟨_,w,
      IsometryEquiv.apply_symm_apply _ _⟩,hz⟩

lemma insert_read {W : E → Config E} (h : p.owner alone X z q) :
    z ∈ (p.insertCells X W).pts ↔ (chart (F := F) X q).symm z ∈ (W q).pts := by
  refine ⟨?_,fun k => ⟨q,h,k⟩⟩
  rintro ⟨y,a,b⟩
  rwa [p.wins_unique h a]

lemma insert_meas {T : Type*} [MeasurableSpace T] {f : T → Config E}
    {W : T → E → Config E} (mf : Measurable f) (mw : Measurable (uncurry W)) :
    Measurable (fun t => p.insertCells (f t) (W t)) := by
  apply measurable_generateFrom (s := generators E)
  rintro _ ⟨K,mk,_,rfl⟩
  let Z := fun v : (T × E) × E => chart (F := F) (f v.1.1) v.1.2 v.2
  have mz : Measurable Z := forward_meas F (mf.comp measurable_fst.fst)
    measurable_fst.snd measurable_snd
  have m := Config.point_exists (P := fun v : (T × E) × E =>
      p.owner alone (f v.1.1) (Z v) v.1.2 ∧ Z v ∈ K) mw
    ((p.owner_meas alone_meas (mf.comp measurable_fst.fst) mz measurable_fst.snd).inter
      (mz mk))
  have n := Config.point_exists (P := fun t : T × E =>
    ∃ z ∈ (W t.1 t.2).pts, p.owner alone (f t.1) (chart (F := F) (f t.1) t.2 z) t.2 ∧
      chart (F := F) (f t.1) t.2 z ∈ K) (p.active_meas.comp mf) m
  convert n.compl using 1
  ext t
  rw [mem_preimage,missing,mem_compl_iff,mem_ofPred_eq]
  constructor
  · rintro h ⟨q,_,y,hy,a,b⟩
    exact h _ ⟨q,a,by rwa [IsometryEquiv.symm_apply_apply]⟩ b
  rintro h z ⟨q,a,b⟩ c
  apply h
  exact ⟨q,a.1,_,b,by rwa [IsometryEquiv.apply_symm_apply],by
    rwa [IsometryEquiv.apply_symm_apply]⟩


end Layout
end Homogeneous
