module

public import ChangeSingles

@[expose] public section

/-!
# Substitution leaves all Voronoi cells and frames fixed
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


variable {u v : E → ℝ}

lemma change_key (h : q ∈ (p.active X).pts) (u : E → ℝ) :
    p.seed (p.changeAll X u) q = p.key.encode () (p.sourcePoint (u q)) := by
  have k : (p.box X q).card = 1 := (p.live_iff.mp h).2
  rw [seed,p.change_box (p.active_selected h)]
  simp only [renew,k,↓reduceIte,unique_eq]

lemma change_active (X : Config E) (u : E → ℝ) :
    p.active (p.changeAll X u) = p.active X := by
  ext y
  rw [active,active,live_iff,live_iff,← p.selected_stable (p.change_edits X u)]
  apply and_congr_right
  intro h
  rw [p.change_box h]
  by_cases k : (p.box X y).card = 1
  · simp only [renew,k,↓reduceIte,in_alone,true_iff]
    exact k
  simp only [renew,k,↓reduceIte]

lemma change_mask (X : Config E) (u : E → ℝ) : p.fixed (p.changeAll X u) = p.fixed X := by
  ext z
  simp only [fixed,mem_ofPred_eq,p.change_active]
  exact forall_congr' fun y => forall_congr' fun h =>
    by rw [p.change_hole (p.active_selected h)]

lemma change_owner (X : Config E) (u : E → ℝ) (z q : E) :
    p.owner alone (p.changeAll X u) z q ↔ p.owner alone X z q := by
  have k (y : E) (hy : y ∈ (p.active X).pts) :=
    p.label_stable (p.active_selected hy) (p.change_edits X u)
  change p.wins _ (p.active _) _ _ ↔ _
  rw [p.change_active]
  apply and_congr_right
  intro h
  exact forall_congr' fun y => forall_congr' fun hy =>
    by simp only [ahead,k q h,k y hy]

lemma repeat_change (X : Config E) (u v : E → ℝ)
    (w : E → ℝ) (e : ∀ q ∈ (p.active X).pts, v q = w q) :
    p.changeAll (p.changeAll X u) v = p.changeAll X w := by
  apply Config.ext
  change (p.changeAll X u).pts ∩ p.fixed (p.changeAll X u) ∪
    p.locate (p.changeAll X u) v '' (p.active (p.changeAll X u)).pts =
    X.pts ∩ p.fixed X ∪ p.locate X w '' (p.active X).pts
  rw [p.change_mask,p.change_active]
  refine congrArg₂ (· ∪ ·) (Set.ext fun z => ?_) (Set.image_congr ?_)
  · exact and_congr_left fun hz => p.change_fixed hz
  intro q h
  rw [locate,locate,p.change_chart (p.active_selected h),e q h]

lemma change_congr (e : ∀ q ∈ (p.active X).pts, u q = v q) :
    p.changeAll X u = p.changeAll X v := by
  apply Config.ext
  exact congrArg (fun D => X.pts ∩ p.fixed X ∪ D) (Set.image_congr (fun q h =>
    by rw [locate,locate,e q h]))


end Layout
end Homogeneous
