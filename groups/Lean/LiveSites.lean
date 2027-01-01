module

public import Reservoir

@[expose] public section

/-!
# Sites selected by their contents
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

def box (X : Config E) (q : E) :=
  inChart (closedBall p.w r) isBounded_closedBall (chart (F := F) X q) X

lemma read_box (X : Config E) (q z : E) :
    z ∈ (p.box X q).pts ↔ chart (F := F) X q z ∈ X.pts ∧ z ∈ closedBall p.w r :=
  read_chart _ _ _ _

lemma chart_hole (X : Config E) (q z : E) :
    chart (F := F) X q z ∈ p.hole X q ↔ z ∈ closedBall p.w r := by
  rw [← p.region_eq,region_mem]

lemma inv_hole (X : Config E) (q z : E) :
    (chart (F := F) X q).symm z ∈ closedBall p.w r ↔ z ∈ p.hole X q := by
  rw [← p.chart_hole,IsometryEquiv.apply_symm_apply]

lemma read_at (X : Config E) (q z : E) :
    (chart (F := F) X q).symm z ∈ (p.box X q).pts ↔ z ∈ X.pts ∧ z ∈ p.hole X q := by
  rw [read_box,IsometryEquiv.apply_symm_apply,inv_hole]

lemma box_agree (h : p.selected X q) (e : Agree q p.span X Y) :
    p.box X q = p.box Y q := by
  ext z
  rw [read_box,read_box,← p.chart_agree (p.small_range e)]
  apply and_congr_left
  intro hz
  apply e
  have m := p.guard_dist h.1.1 ((p.hole_sub _ _) ((p.chart_hole X q z).mpr hz))
  unfold span
  linarith [p.b_pos,p.positiveR]

lemma box_move {g : E ≃ᵢ E} (a : g ∈ S.moves) (h : p.selected X q) :
    p.box (carry g X) (g q) = p.box X q := by
  ext z
  rw [read_box,read_box,p.chart_move a h.1.1,carry_mem]

def live (V : Set (Cloud E)) (X : Config E) :=
  cut {q | p.box X q ∈ V} (p.sites X)

lemma live_iff {V : Set (Cloud E)} : q ∈ (p.live V X).pts ↔ p.selected X q ∧ p.box X q ∈ V :=
  and_congr_left fun _ => p.is_site _ _

variable [BorelSpace E] [ProperSpace E] {V : Set (Cloud E)}

lemma box_meas {T : Type*} [MeasurableSpace T] {f : T → Config E} {u : T → E}
    (mf : Measurable f) (mu : Measurable u) :
    Measurable (fun t => p.box (f t) (u t)) :=
  inChart_meas measurableSet_closedBall isBounded_closedBall
    (reverse_meas F (mf.comp measurable_fst) (mu.comp measurable_fst) measurable_snd) mf

lemma live_stationary (m : MeasurableSet V) : StationarySites S (p.live V) p.span where
  hr := p.span_pos
  meas := Config.variable_cut (A := fun X => {q | p.box X q ∈ V}) p.sites_meas
    ((p.box_meas measurable_fst measurable_snd) m)
  move g hg X := by
    ext z
    obtain ⟨y,rfl⟩ := g.surjective z
    rw [carry_mem,live_iff,live_iff,p.selected_move hg]
    exact and_congr_right fun h => by rw [p.box_move hg h]
  local_test := by
    intro X Y q e
    rw [live_iff,live_iff,← p.selected_agree e]
    exact and_congr_right fun h => by rw [p.box_agree h e]

lemma box_of_anchor (X : Config E) (i : ℕ) :
    p.box X (p.anchor i X) = p.observations X i := rfl

end Layout
end Homogeneous
