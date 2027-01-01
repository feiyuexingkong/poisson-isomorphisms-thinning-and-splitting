module

public import SitesBorel

@[expose] public section

/-!
# Equivariance of the selected field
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

variable {g : E ≃ᵢ E}

lemma near_move (F : FrameFamily S) (g : E ≃ᵢ E) (X : Config E) (q : E) :
    near (F := F) (carry g X) (g q) = carry g (near (F := F) X q) := by
  unfold near
  rw [carry_cut]
  congr 2
  ext z
  rw [mem_preimage,mem_closedBall,mem_closedBall,g.isometry.dist_eq]

lemma witness_move (g : E ≃ᵢ E) (X : Config E) (q z : E) :
    p.witness (carry g X) (g q) (g z) ↔ p.witness X q z := by
  simp only [witness,carry_mem,g.isometry.dist_eq]

lemma chart_move (a : g ∈ S.moves) (h : p.raw X q) (z : E) :
    chart (F := F) (carry g X) (g q) z = g (chart (F := F) X q z) := by
  unfold chart
  rw [near_move]
  exact (F.equiv _ a _ h.1).2 z

lemma raw_forward (a : g ∈ S.moves) (h : p.raw X q) :
    p.raw (carry g X) (g q) := by
  refine ⟨?_,(p.chart_move a h S.o).trans (congrArg g h.2.1),?_⟩
  · rw [near_move]
    exact (F.equiv _ a _ h.1).1
  obtain ⟨z,hz,un⟩ := h.2.2
  refine ⟨g z,(p.witness_move g X q z).mpr hz,?_⟩
  intro y
  obtain ⟨u,rfl⟩ := g.surjective y
  exact fun hu => congrArg g (un _ ((p.witness_move _ _ _ _).mp hu))

lemma raw_move (a : g ∈ S.moves) : p.raw (carry g X) (g q) ↔ p.raw X q := by
  refine ⟨fun h => ?_,p.raw_forward a⟩
  simpa only [carry_symm,IsometryEquiv.symm_apply_apply] using
    p.raw_forward (S.inv _ a) h

lemma hole_move (a : g ∈ S.moves) (h : p.raw X q) (z : E) :
    g z ∈ p.hole (carry g X) (g q) ↔ z ∈ p.hole X q := by
  simp only [hole,center,p.chart_move a h,mem_closedBall,g.isometry.dist_eq]

lemma selected_forward (a : g ∈ S.moves) (h : p.selected X q) :
    p.selected (carry g X) (g q) := by
  refine ⟨⟨p.raw_forward a h.1.1,?_⟩,?_⟩
  · intro z
    obtain ⟨u,rfl⟩ := g.surjective z
    rw [carry_mem,p.raw_move a,g.isometry.dist_eq]
    exact fun hu hv hd => congrArg g (h.1.2 u hu hv hd)
  intro z
  obtain ⟨u,rfl⟩ := g.surjective z
  rw [carry_mem,p.hole_move a h.1.1,guard,center,p.chart_move a h.1.1,mem_closedBall,
    g.isometry.dist_eq]
  exact h.2 u

lemma selected_move (a : g ∈ S.moves) :
    p.selected (carry g X) (g q) ↔ p.selected X q := by
  refine ⟨fun h => ?_,p.selected_forward a⟩
  simpa only [carry_symm,IsometryEquiv.symm_apply_apply] using
    p.selected_forward (S.inv _ a) h

lemma sites_move (a : g ∈ S.moves) (X : Config E) :
    p.sites (carry g X) = carry g (p.sites X) := by
  ext z
  obtain ⟨u,rfl⟩ := g.surjective z
  rw [carry_mem,is_site,is_site,p.selected_move a]

lemma area_move (a : g ∈ S.moves) (X : Config E) (z : E) :
    g z ∈ p.openArea (carry g X) ↔ z ∈ p.openArea X := by
  constructor
  · exact fun h y hy hz => h _ (p.selected_forward a hy) ((p.hole_move a hy.1.1 _).mpr hz)
  intro h y hy
  obtain ⟨u,rfl⟩ := g.surjective y
  have t := (p.selected_move a).mp hy
  exact fun hz => h _ t ((p.hole_move a t.1.1 _).mp hz)

lemma exterior_move (a : g ∈ S.moves) (X : Config E) :
    p.exterior (carry g X) = carry g (p.exterior X) := by
  ext z
  obtain ⟨u,rfl⟩ := g.surjective z
  rw [carry_mem]
  exact and_congr (carry_mem g X u) (p.area_move a X u)

variable [BorelSpace E] [ProperSpace E]

lemma extra_move (a : g ∈ S.moves) (h : p.raw X q) :
    p.extra (carry g X) (g q) = g (p.extra X q) :=
  ((p.extra_spec (p.raw_forward a h)).2 _ ((p.witness_move _ _ _ _).mpr (p.extra_spec h).1)).symm

lemma label_move (a : g ∈ S.moves) (h : p.raw X q) :
    p.label (carry g X) (g q) = p.label X q := by
  unfold label
  congr 1
  apply (chart (F := F) (carry g X) (g q)).injective
  rw [IsometryEquiv.apply_symm_apply,p.extra_move a h,p.chart_move a h,
    IsometryEquiv.apply_symm_apply]

end Layout
end Homogeneous
