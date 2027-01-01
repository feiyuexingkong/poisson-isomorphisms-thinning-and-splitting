module

public import FiniteFrames

@[expose] public section

/-!
# Fixed range of the anchor tests

A candidate is checked inside its reference ball. Once accepted,
all its data and its guard lie within the deterministic radius b.
Only the exclusion of competing candidates needs a larger window.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}

def Agree (x : E) (s : ℝ) (X Y : Config E) :=
  ∀ z, dist z x ≤ s → (z ∈ X.pts ↔ z ∈ Y.pts)

namespace Agree
variable {x y : E} {s t : ℝ} {X Y : Config E}

omit [MeasurableSpace E] in
lemma symm (h : Agree x s X Y) : Agree x s Y X := fun z hz => (h z hz).symm

omit [MeasurableSpace E] in
lemma within (h : Agree x s X Y) (m : t + dist y x ≤ s) : Agree y t X Y :=
  fun z hz => h z ((dist_triangle _ _ _).trans (by linarith))

omit [MeasurableSpace E] in
lemma mono (h : Agree x s X Y) (m : t ≤ s) : Agree x t X Y :=
  fun z hz => h z (hz.trans m)

end Agree

variable {S : Scene η} {F : FrameFamily S} {r : ℝ}
namespace Layout
variable (p : Layout F r) {X Y : Config E} {q y : E}

lemma center_dist (h : p.raw X q) : dist (p.center X q) q = dist S.o p.w := by
  calc
    _ = dist (chart (F := F) X q p.w) (chart (F := F) X q S.o) := congrArg (dist _) h.2.1.symm
    _ = dist S.o p.w := ((chart (F := F) X q).isometry.dist_eq _ _).trans (dist_comm _ _)

lemma hole_sub (X : Config E) (q : E) : p.hole X q ⊆ p.guard X q :=
  closedBall_subset_closedBall (by linarith [p.positiveR])

lemma guard_dist (h : p.raw X q) {z : E} (hz : z ∈ p.guard X q) : dist z q ≤ p.b := by
  unfold b
  linarith [mem_closedBall.mp hz,p.center_dist h,dist_triangle z (p.center X q) q]

lemma guard_far (h : p.raw X q) {z : E} (hz : z ∈ p.guard X q) : p.R < dist z q := by
  linarith [mem_closedBall.mp hz,p.center_dist h,p.remote,dist_triangle (p.center X q) z q,
    dist_comm (p.center X q) z]

lemma guards_disjoint (h : p.separated X q) (f : p.separated X y) (ne : y ≠ q) :
    Disjoint (p.guard X q) (p.guard X y) := by
  apply Set.disjoint_left.mpr
  intro z hz hy
  apply ne
  apply h.2 y (p.raw_point f.1) f.1
  linarith [p.guard_dist h.1 hz,p.guard_dist f.1 hy,dist_triangle y z q,dist_comm z y]

lemma near_agree (e : Agree q p.R X Y) :
    near (F := F) X q = near (F := F) Y q := by
  ext z
  exact and_congr_left fun hz => e _ ((mem_closedBall.mp hz).trans p.u_lt_R.le)

lemma chart_agree (e : Agree q p.R X Y) :
    chart (F := F) X q = chart (F := F) Y q := congrArg F.frame (p.near_agree e)

lemma witness_agree (e : Agree q p.R X Y) (z : E) :
    p.witness X q z ↔ p.witness Y q z := and_congr_left fun h => e _ h.2

lemma raw_agree (e : Agree q p.R X Y) : p.raw X q ↔ p.raw Y q := by
  simp only [raw,p.near_agree e,p.chart_agree e]
  exact and_congr_right fun _ => and_congr_right fun _ => existsUnique_congr (p.witness_agree e)

lemma small_range (e : Agree q p.span X Y) : Agree q p.R X Y :=
  e.mono (by unfold span; linarith [p.b_pos])

lemma separated_of (e : Agree q p.span X Y) (h : p.separated X q) : p.separated Y q := by
  refine ⟨(p.raw_agree (p.small_range e)).mp h.1,?_⟩
  intro y _ hy hd
  have a := (p.raw_agree (e.within (by unfold span; linarith : p.R + dist y q ≤ p.span))).mpr hy
  exact h.2 y (p.raw_point a) a hd

lemma selected_of (e : Agree q p.span X Y) (h : p.selected X q) : p.selected Y q := by
  refine ⟨p.separated_of e h.1,?_⟩
  have c : p.center X q = p.center Y q :=
    congrArg (fun t : E ≃ᵢ E => t p.w) (p.chart_agree (p.small_range e))
  intro z hz hq
  unfold guard at hq
  unfold hole
  rw [← c] at hq ⊢
  apply h.2 _ _ hq
  exact (e _ ((p.guard_dist h.1.1 hq).trans (by unfold span; linarith [p.b_pos,p.positiveR]))).mpr hz

lemma selected_agree (e : Agree q p.span X Y) : p.selected X q ↔ p.selected Y q :=
  ⟨p.selected_of e,p.selected_of e.symm⟩

end Layout
end Homogeneous
