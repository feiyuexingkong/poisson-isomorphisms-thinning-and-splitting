module

public import Painted

@[expose] public section

/-!
# One local radius suffices for all colors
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


def reach (s D : ℝ) := p.span + 4*p.b + 3*s + 2*D

lemma supply_near {x : E} {s D : ℝ} (h : p.Regular u.V X)
    (hd : ∃ y ∈ (p.live u.V X).pts, dist y x ≤ D)
    (e : Agree x (p.reach s D) X Y) (hz : dist z x ≤ p.b + s) :
    p.supply u X z = p.supply u Y z := by
  obtain ⟨y,hy,hdy⟩ := hd
  have w := p.host_wins h z
  apply p.local_supply w
  apply e.within
  unfold reach
  linarith [p.wins_dist w hy,dist_triangle y x z,dist_comm z x]

lemma local_piece {x : E} {s D : ℝ} (h : p.Regular u.V X)
    (hd : ∃ y ∈ (p.live u.V X).pts, dist y x ≤ D)
    (e : Agree x (p.reach s D) X Y) (hq : p.selected X q)
    (hnear : dist q x ≤ p.b + s) :
    p.piece u f X q = p.piece u f Y q := by
  have ee := p.supply_near u h hd e hnear
  obtain ⟨y,_,hb⟩ := hd
  have a : Agree q p.span X Y := e.within (by
    unfold reach
    linarith [p.b_pos,dist_nonneg (x := q) (y := x),dist_nonneg (x := y) (y := x)])
  unfold piece tapeAt
  rw [p.box_agree hq a,ee]

variable {f}
theorem determined (sub : ∀ c, f c ⊆ c) {x : E} {s D : ℝ} (h : p.Regular u.V X)
    (hd : ∃ y ∈ (p.live u.V X).pts, dist y x ≤ D)
    (e : Agree x (p.reach s D) X Y) :
    agrees (p.output d i u sub) x s X Y := by
  intro z hz m
  have hp : 0 ≤ D := by obtain ⟨_,_,hm⟩ := hd; exact dist_nonneg.trans hm
  have hs : 0 ≤ s := dist_nonneg.trans hz
  have near : Agree z (p.span+p.b) X Y := e.within (by unfold reach; linarith [p.b_pos])
  change p.emits d i u f X z m ↔ p.emits d i u f Y z m
  by_cases ho : z ∈ p.openArea X
  · have t := (p.outside_agree near).mp ho
    have c : p.coin u X z = p.coin u Y z :=
      congrArg (fun a => (unpack a).1) (p.supply_near u h hd e (by linarith [p.b_pos] : dist z x ≤ p.b+s))
    rw [p.emit_outside d i u sub ho,p.emit_outside d i u sub t,c,
      e _ (by unfold reach; linarith [p.span_pos,p.b_pos] : dist z x ≤ p.reach s D)]
  unfold openArea at ho
  simp only [mem_ofPred_eq,not_forall,not_not] at ho
  obtain ⟨q,hq,hm⟩ := ho
  have hb := p.guard_dist hq.1.1 ((p.hole_sub X q) hm)
  have hnear : dist q x ≤ p.b + s := by linarith [dist_triangle q z x,dist_comm z q]
  have a : Agree q p.span X Y := e.within (by unfold reach; linarith [p.b_pos])
  have c := p.chart_agree (p.small_range a)
  have hy : z ∈ p.hole Y q := by unfold hole center; rwa [← c]
  rw [p.emit_inside d i u sub hq hm,
    p.emit_inside d i u sub (p.selected_of a hq) hy,c,p.local_piece u f h hd e hq hnear]

end Layout
end Homogeneous
