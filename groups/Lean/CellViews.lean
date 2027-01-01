module

public import CloudRefresh

@[expose] public section

/-!
# Voronoi cells and their exact observations in local frames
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

def cell (t : Config E × E) := {z | p.owner alone t.1 z t.2}

def view (t : Config E × E) (Y : Config E) :=
  carry (chart (F := F) t.1 t.2).symm (cut (p.cell t) Y)

lemma cell_meas (X : Config E) (q : E) : MeasurableSet (p.cell (X,q)) :=
  p.owner_meas alone_meas (measurable_const (a := X)) measurable_id (measurable_const (a := q))

lemma view_meas : Measurable (uncurry p.view) := by
  apply carry_meas (g := fun t : (Config E × E) × Config E =>
    (chart (F := F) t.1.1 t.1.2).symm) (x := fun t => cut (p.cell t.1) t.2)
  · exact reverse_meas F measurable_fst.fst.fst measurable_fst.fst.snd measurable_snd
  exact Config.variable_cut (A := fun t => p.cell t.1) measurable_snd
    (p.owner_meas alone_meas measurable_fst.fst.fst measurable_snd measurable_fst.fst.snd)

def observer : Tree.Observations E (Config E × E) (Config E) p.cell where
  view := p.view
  measurable := p.view_meas
  sees t U V := by
    let g := chart (F := F) t.1 t.2
    have h (Y : Config E) : carry g (p.view t Y) = cut (p.cell t) Y :=
      carry_symm g.symm _
    exact ⟨fun e => (h _).symm.trans ((congrArg (carry g) e).trans (h _)),
      congrArg (carry g.symm)⟩

lemma view_read (X Y : Config E) (q z : E) :
    (chart (F := F) X q).symm z ∈ (p.view (X,q) Y).pts ↔
      z ∈ Y.pts ∧ p.owner alone X z q := carry_mem _ _ z

def chartsAt (X : Config E) (i : ℕ) := (X,p.anchor i X)

lemma charts_meas : Measurable p.chartsAt := Measurable.of_eval fun i =>
  measurable_id.prodMk (p.anchor_meas i)

lemma partition (h : p.Regular alone X) (ν : Measure (Config E)) :
    Tree.Partition ν p.cell (p.chartsAt X) where
  sets i := p.cell_meas _ _
  disjoint := by
    intro i j ne
    exact Set.disjoint_left.mpr fun z a b =>
      ne (p.anchors_distinct h.1 (p.wins_unique a b))
  covers := by
    filter_upwards with Y z _
    have a := p.host_wins h z
    refine ⟨p.rank X (p.host alone X z),?_⟩
    change p.owner alone X z (p.anchor _ X)
    rwa [p.anchor_rank ((p.is_site _ _).mpr (p.owner_site a))]

lemma view_move {g : E ≃ᵢ E} (a : g ∈ S.moves) (h : p.selected X q) (Y : Config E) :
    p.view (carry g X,g q) (carry g Y) = p.view (X,q) Y := by
  apply Config.ext
  ext z
  obtain ⟨y,rfl⟩ := (chart (F := F) X q).symm.surjective z
  rw [view_read,← p.chart_inv_move a h,p.view_read,carry_mem,p.owner_move a alone_meas]

lemma same_view (e : p.cell (X,q) = p.cell (A,q))
    (f : chart (F := F) X q = chart (F := F) A q) :
    p.view (X,q) = p.view (A,q) := by
  funext Y
  change carry (chart (F := F) X q).symm (cut (p.cell (X,q)) Y) = _
  rw [e,f]
  rfl

variable [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]

lemma change_view (h : p.selected X q) (u : E → ℝ) :
    p.view (p.changeAll X u,q) = p.view (X,q) :=
  p.same_view (Set.ext fun z => p.change_owner X u z q) (p.change_chart h u)


end Layout
end Homogeneous
