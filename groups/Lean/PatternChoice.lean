module

public import SitesBorel

@[expose] public section

/-!
# A bounded pattern forcing a selected ball
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
variable {S : Scene η} {F : FrameFamily S} {r : ℝ}


structure Pattern (p : Layout F r) where
  d : ℝ
  hd : 0 < d
  z : E
  far : ∀ q ∈ closedBall S.o d, ∀ y ∈ ball z 1, p.L < dist y q ∧ dist y q ≤ p.R
  positive : iid η F.n
    {x | (∀ i, x i ∈ closedBall S.o d) ∧ ofCloud (sample x) ∈ F.family} ≠ 0

omit [MeasurableSpace E] in
lemma distant [ProperSpace E] [NoncompactSpace E] (o : E) (t : ℝ) :
    ∃ x : E, t < dist o x := by
  by_contra! h
  have e : closedBall o t = univ := Set.eq_univ_of_forall fun x =>
    mem_closedBall.mpr ((dist_comm _ _).trans_le (h x))
  apply NoncompactSpace.noncompact_univ (X := E)
  rw [← e]
  exact isCompact_closedBall _ _

theorem layout_exists [ProperSpace E] [NoncompactSpace E] (F : FrameFamily S) (hr : 0 < r) :
    ∃ p : Layout F r, Nonempty (Pattern p) := by
  obtain ⟨d,hd,h⟩ := F.positive
  let L := F.u + 2*r + 2
  obtain ⟨z,hz⟩ := distant S.o (L + d + 1)
  let R := dist S.o z + d + 1
  obtain ⟨w,hw⟩ := distant S.o (2*R + r)
  have hL : F.u + 2*r + 1 < L := by unfold L; linarith
  have hR : L < R := by unfold R; linarith
  let p : Layout F r := ⟨hr,L,R,w,hL,hR,hw⟩
  refine ⟨p,⟨⟨d,hd,z,?_,h⟩⟩⟩
  intro q hq y hy
  change L < dist y q ∧ dist y q ≤ dist S.o z + d + 1
  rw [mem_closedBall] at hq
  rw [mem_ball] at hy
  constructor
  · linarith [dist_triangle S.o q z,dist_triangle q y z,dist_comm S.o q,dist_comm q y]
  linarith [dist_triangle y z q,dist_triangle z S.o q,dist_comm z S.o,dist_comm S.o q]

namespace Pattern
variable {p : Layout F r} (t : Pattern p)

def base := closedBall S.o t.d
def extra := ball t.z 1
def whole := closedBall S.o (p.span + t.d)
def rest := t.whole \ (t.base ∪ t.extra)

lemma disjoint : Disjoint t.base t.extra := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have := (t.far _ hx _ hy).1
  rw [dist_self] at this
  linarith [p.positiveL]

lemma base_sub : t.base ⊆ t.whole :=
  closedBall_subset_closedBall (by linarith [p.span_pos])

lemma extra_sub : t.extra ⊆ t.whole := by
  intro y hy
  have h := (t.far S.o (mem_closedBall_self t.hd.le) _ hy).2
  apply mem_closedBall.mpr
  unfold Layout.span
  linarith [t.hd,p.b_pos]

def success (X : Config E) :=
  cut t.base X ∈ F.family ∧ Config.count t.extra X = 1 ∧ X ∈ miss t.rest

end Pattern
end Homogeneous
