module

public import AnchorGeometry

@[expose] public section

/-!
# Stability under simultaneous replacements

No point of a selected ball can belong to a candidate, since a partner
would have to be both inside the guard and outside the ball. A raw
candidate's entire test neighborhood is therefore unchanged by edits
in any number of selected balls.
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

def openArea (X : Config E) := {z | ∀ q, p.selected X q → z ∉ p.hole X q}

def exterior (X : Config E) := cut (p.openArea X) X

def Edits (X Y : Config E) := ∀ z ∈ p.openArea X, z ∈ X.pts ↔ z ∈ Y.pts

lemma edits_one (h : p.selected X q) (e : outsideEq (p.hole X q) X Y) :
    p.Edits X Y := fun z hz => e z (hz q h)

lemma edits_exterior (X : Config E) : p.Edits X (p.exterior X) :=
  fun _ h => (and_iff_left h).symm

lemma ring_outside (h : p.separated X q) {z : E}
    (hz : z ∈ p.guard X q) (no : z ∉ p.hole X q) : z ∈ p.openArea X := by
  intro y hy m
  by_cases e : y = q
  · exact no (e ▸ m)
  exact Set.disjoint_left.mp (p.guards_disjoint h hy.1 e) hz ((p.hole_sub _ _) m)

lemma guard_clean (e : p.Edits X Y) (h : p.selected X q)
    {z : E} (hz : z ∈ Y.pts) (m : z ∈ p.guard X q) : z ∈ p.hole X q := by
  by_contra no
  exact no (h.2 _ ((e z (p.ring_outside h.1 m no)).mpr hz) m)

lemma no_raw_in_guard {Z : Config E} (h : p.raw Z y)
    (clean : ∀ z ∈ Z.pts, z ∈ p.guard X q → z ∈ p.hole X q) : y ∉ p.guard X q := by
  intro m
  have hy := mem_closedBall.mp (clean _ (p.raw_point h) m)
  obtain ⟨z,⟨hz,far,close⟩,_⟩ := h.2.2
  have hc : z ∈ p.guard X q := mem_closedBall.mpr
    ((dist_triangle z y _).trans (by linarith))
  have hv := mem_closedBall.mp (clean _ hz hc)
  linarith [dist_triangle z (p.center X q) y,dist_comm y (p.center X q),p.diameter]

lemma unchanged (e : p.Edits X Y) (h : p.raw X q ∨ p.raw Y q) :
    Agree q p.R X Y := by
  intro z hz
  apply e
  intro y hy m
  have ht : q ∈ p.guard X y := mem_closedBall.mpr
    ((dist_triangle q z _).trans (by linarith [mem_closedBall.mp m,dist_comm z q]))
  rcases h with h|h
  · exact p.no_raw_in_guard h hy.2 ht
  exact p.no_raw_in_guard h (fun _ hp => p.guard_clean e hy hp) ht

lemma raw_stable (e : p.Edits X Y) : p.raw X q ↔ p.raw Y q :=
  ⟨fun h => (p.raw_agree (p.unchanged e (Or.inl h))).mp h,
    fun h => (p.raw_agree (p.unchanged e (Or.inr h))).mpr h⟩

lemma separated_stable (e : p.Edits X Y) : p.separated X q ↔ p.separated Y q := by
  refine ⟨fun h => ⟨(p.raw_stable e).mp h.1,?_⟩,fun h => ⟨(p.raw_stable e).mpr h.1,?_⟩⟩
  · intro y _ hy
    have a := (p.raw_stable e).mpr hy
    exact h.2 _ (p.raw_point a) a
  intro y _ hy
  have a := (p.raw_stable e).mp hy
  exact h.2 _ (p.raw_point a) a

lemma selected_stable (e : p.Edits X Y) : p.selected X q ↔ p.selected Y q := by
  unfold selected
  rw [← p.separated_stable e]
  apply and_congr_right
  intro h
  have c : p.center X q = p.center Y q :=
    congrArg (fun t : E ≃ᵢ E => t p.w) (p.chart_agree (p.unchanged e (Or.inl h.1)))
  unfold guard hole
  rw [← c]
  constructor
  · intro a z hz t
    exact p.guard_clean e ⟨h,a⟩ hz t
  intro a z hz t
  by_contra no
  exact no (a _ ((e z (p.ring_outside h t no)).mp hz) t)

lemma sites_stable (e : p.Edits X Y) : p.sites Y = p.sites X := by
  ext z
  rw [is_site,is_site,p.selected_stable e]

lemma area_stable (e : p.Edits X Y) : p.openArea Y = p.openArea X := by
  ext z
  unfold openArea
  simp only [mem_ofPred_eq,← p.selected_stable e]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro h
  unfold hole center
  rw [p.chart_agree (p.unchanged e (Or.inl h.1.1))]

lemma exterior_stable (e : p.Edits X Y) : p.exterior Y = p.exterior X := by
  ext z
  simp only [exterior,cut,mem_inter_iff,p.area_stable e]
  exact and_congr_left fun h => (e _ h).symm

end Layout
end Homogeneous
