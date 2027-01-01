module

public import CertifiedCells

@[expose] public section

/-!
# A single test determines both directions on all smaller windows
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


variable {s t : ℝ}

namespace Lens

variable {p : Layout F r} (h : p.Lens X Y s t)
include h

lemma fixed_agree (k : dist z S.o ≤ s) (a : z ∈ p.fixed X) : z ∈ p.fixed Y := by
  intro q hq d
  have r := p.guard_dist (p.active_selected hq).1.1 (p.hole_sub _ _ d)
  have l : dist q S.o ≤ s+t := by
    linarith [dist_triangle q z S.o,dist_comm z q,h.1.far]
  exact a _ ((h.same_active (q := q) (by linarith [h.wide])).mpr hq) (by rwa [h.near_hole l])

variable [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]

lemma change_local {u v : E → ℝ}
    (e : ∀ q ∈ (p.active X).pts, dist q S.o ≤ s+t → u q = v q) :
    Agree S.o s (p.changeAll X u) (p.changeAll Y v) := by
  intro z k
  by_cases a : z ∈ p.fixed X
  · rw [p.change_fixed a,p.change_fixed (h.fixed_agree k a)]
    exact h.2.2 z (by linarith [h.wide])
  unfold fixed at a
  simp only [mem_ofPred_eq,not_forall,not_not] at a
  obtain ⟨q,hq,d⟩ := a
  have r := p.guard_dist (p.active_selected hq).1.1 (p.hole_sub _ _ d)
  have l : dist q S.o ≤ s+t := by
    linarith [dist_triangle q z S.o,dist_comm z q,h.1.far]
  have j := (h.same_active (q := q) (by linarith [h.wide])).mp hq
  have m : z ∈ p.hole Y q := by rwa [← h.near_hole l]
  rw [p.change_inside hq d,p.change_inside j m,locate,locate,h.near_frame l,e q hq l]

lemma seed_local (a : p.selected X q) (k : dist q S.o ≤ s+t) :
    p.seed X q = p.seed Y q := by
  have eq := h.local_eq (q := q) (by linarith [h.wide])
  rw [seed,seed,p.box_agree a eq]

variable [Nonempty E] (geo : Geodesic E) (ν : Measure (Config E)) [IsProbabilityMeasure ν]
include geo

lemma unpack_local (a : p.selected X q) (k : dist q S.o ≤ s+t) :
    p.unpack ν X q = p.unpack ν Y q := by
  rw [unpack,unpack,p.law_congr ν (h.views geo k),h.seed_local a k]

lemma pack_local (u : Agree S.o (s+4*t) A B) :
    Agree S.o s (p.pack ν (X,A)) (p.pack ν (Y,B)) := by
  refine h.change_local (u := p.combine ν X A) (v := p.combine ν Y B) ?_
  intro q a k
  have e : Codes.shape ν p.view_meas (X,q) = Codes.shape ν p.view_meas (Y,q) :=
    p.law_congr ν (h.views geo k)
  simp only [combine,Codes.put,e,h.same_seen geo k u,h.seed_local (p.active_selected a) k]

lemma split_local :
    Agree S.o s (p.split ν X).1 (p.split ν Y).1 ∧
    Agree S.o s (p.split ν X).2 (p.split ν Y).2 := by
  refine ⟨h.change_local (u := fun q => (p.unpack ν X q).2)
    (v := fun q => (p.unpack ν Y q).2) (fun _ a k =>
      congrArg Prod.snd (h.unpack_local geo ν (p.active_selected a) k)),?_⟩
  intro z k
  change (∃ q, p.owner alone X z q ∧ (chart (F := F) X q).symm z ∈
    (p.unpack ν X q).1.pts) ↔ (∃ q, p.owner alone Y z q ∧
      (chart (F := F) Y q).symm z ∈ (p.unpack ν Y q).1.pts)
  refine exists_congr fun q => ?_
  rw [← h.respects k]
  apply and_congr_right
  intro a
  have d := h.nearby k a
  rw [h.near_frame d,h.unpack_local geo ν (p.owner_site a) d]

end Lens

end Layout
end Homogeneous
