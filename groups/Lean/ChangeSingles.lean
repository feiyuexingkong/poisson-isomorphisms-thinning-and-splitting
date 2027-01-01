module

public import SitePoint

@[expose] public section

/-!
# Pointwise substitution in every selected singleton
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


abbrev active (X : Config E) := p.live alone X

omit [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η] [BorelSpace E] [ProperSpace E] in
lemma active_selected (h : q ∈ (p.active X).pts) : p.selected X q := (p.live_iff.mp h).1

omit [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η] in
lemma active_meas : Measurable p.active := (p.live_stationary alone_meas).meas

def fixed (X : Config E) := {z | ∀ q ∈ (p.active X).pts, z ∉ p.hole X q}

def locate (X : Config E) (u : E → ℝ) (q : E) :=
  chart (F := F) X q (p.sourcePoint (u q))

variable {u v : E → ℝ}

lemma locate_mem (X : Config E) (u : E → ℝ) (q : E) :
    p.locate X u q ∈ p.hole X q := (p.chart_hole _ _ _).mpr (p.source_mem _)

lemma locate_dist (u : E → ℝ) (h : q ∈ (p.active X).pts) :
    dist (p.locate X u q) q ≤ p.b :=
  p.guard_dist (p.active_selected h).1.1 ((p.hole_sub _ _) (p.locate_mem _ _ _))

def changeAll (X : Config E) (u : E → ℝ) : Config E where
  pts := X.pts ∩ p.fixed X ∪ p.locate X u '' (p.active X).pts
  locallyFinite D b := by
    rw [union_inter_distrib_right]
    apply Set.Finite.union
    · exact (X.locallyFinite _ b).subset (fun _ h => ⟨h.1.1,h.2⟩)
    obtain ⟨d,h⟩ := (isBounded_iff_subset_closedBall S.o).mp b
    have f := (p.active X).locallyFinite (closedBall S.o (p.b+d)) isBounded_closedBall
    apply (f.image (p.locate X u)).subset
    rintro _ ⟨⟨q,hq,rfl⟩,hz⟩
    exact ⟨q,⟨hq,mem_closedBall.mpr ((dist_triangle_left _ _ _).trans
      (add_le_add (p.locate_dist u hq)
        (mem_closedBall.mp (h hz))))⟩,rfl⟩

lemma change_fixed (h : z ∈ p.fixed X) :
    z ∈ (p.changeAll X u).pts ↔ z ∈ X.pts := by
  refine ⟨?_,fun hz => Or.inl ⟨hz,h⟩⟩
  rintro (⟨a,_⟩|⟨q,hq,rfl⟩)
  · exact a
  exact (h q hq (p.locate_mem _ _ _)).elim

lemma change_edits (X : Config E) (u : E → ℝ) : p.Edits X (p.changeAll X u) :=
  fun _ hz => (p.change_fixed (fun q hq => hz q (p.active_selected hq))).symm

lemma change_chart (h : p.selected X q) (u : E → ℝ) :
    chart (F := F) (p.changeAll X u) q = chart (F := F) X q :=
  (p.chart_agree (p.unchanged (p.change_edits _ _) (Or.inl h.1.1))).symm

lemma change_hole (h : p.selected X q) (u : E → ℝ) :
    p.hole (p.changeAll X u) q = p.hole X q := by
  rw [← p.region_eq,p.change_chart h, p.region_eq]

lemma change_inside (h : q ∈ (p.active X).pts) (hz : z ∈ p.hole X q) :
    z ∈ (p.changeAll X u).pts ↔ p.locate X u q = z := by
  refine ⟨?_,fun e => Or.inr ⟨q,h,e⟩⟩
  rintro (⟨_,a⟩|⟨y,hy,rfl⟩)
  · exact (a q h hz).elim
  rw [p.hole_unique (p.active_selected h) (p.active_selected hy) hz (p.locate_mem _ _ _)]

lemma change_box (h : p.selected X q) (u : E → ℝ) :
    p.box (p.changeAll X u) q = renew p.sourcePoint (p.box X q,u q) := by
  ext z
  rw [read_box,p.change_chart h]
  by_cases k : p.box X q ∈ alone
  · have a : q ∈ (p.active X).pts := p.live_iff.mpr ⟨h,k⟩
    change (p.box X q).card = 1 at k
    simp only [renew,k,↓reduceIte]
    change _ ↔ z ∈ ({p.sourcePoint (u q)} : Finset E)
    rw [Finset.mem_singleton]
    constructor
    · rintro ⟨e,hz⟩
      exact (chart (F := F) X q).injective
        ((p.change_inside a ((p.chart_hole _ _ _).mpr hz)).mp e).symm
    intro e
    subst z
    exact ⟨Or.inr ⟨q,a,rfl⟩,p.source_mem _⟩
  change (p.box X q).card ≠ 1 at k
  simp only [renew,k,↓reduceIte,p.read_box]
  refine and_congr_left fun hz => p.change_fixed ?_
  intro y hy e
  have eq := p.hole_unique h (p.active_selected hy) ((p.chart_hole _ _ _).mpr hz) e
  subst y
  exact k (p.live_iff.mp hy).2


end Layout
end Homogeneous
