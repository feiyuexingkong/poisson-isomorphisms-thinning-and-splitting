module

public import SupplyMotion
public import SeparateTapes

@[expose] public section

/-!
# Recording an exterior sequence and the local marked clouds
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


open PoissonGroups.Binary (seeds unpack unpack_mp tape tape_meas decorate decorate_mp)

def attachIndex (X : Config E) (i : ℕ) := position S.o X (p.anchor i X)

lemma attach_meas : Measurable p.attachIndex := by
  have : Nonempty E := ⟨S.o⟩
  exact Measurable.of_eval fun i => (position_meas S.o).comp
    (measurable_id.prodMk (p.anchor_meas i))

lemma anchor_exterior (X : Config E) (i : ℕ) : p.anchor i (p.exterior X) = p.anchor i X := by
  unfold anchor
  rw [p.sites_stable (p.edits_exterior X)]

lemma attach_injective (h : X ∈ p.plentiful) : Injective (p.attachIndex X) :=
  fun i j e => p.anchors_distinct h (position_inj S.o X
    (p.point (p.is_selected h i)) (p.point (p.is_selected h j)) e)

def tapeAt (u : Source E) (X : Config E) (q : E) :=
  fun k : ℕ => (unpack (p.supply u X q)).2 (0,k)

def piece (u : Source E) (f : Cloud E → Cloud E) (X : Config E) (q : E) :=
  tape (f (p.box X q)) (p.tapeAt u X q)

lemma piece_meas (u : Source E) {f : Cloud E → Cloud E} (mf : Measurable f)
    {T : Type*} [MeasurableSpace T] {c : T → Config E} {a : T → E}
    (mc : Measurable c) (ma : Measurable a) :
    Measurable (fun t => p.piece u f (c t) (a t)) :=
  tape_meas.comp ((mf.comp (p.box_meas mc ma)).prodMk
    (Measurable.of_eval fun k => (measurable_pi_apply (0,k)).comp
      (unpack_mp.measurable.snd.comp (p.supply_meas u mc ma))))

lemma piece_move (u : Source E) (f : Cloud E → Cloud E)
    {g : E ≃ᵢ E} (a : g ∈ S.moves) (h : p.selected X q) :
    p.piece u f (carry g X) (g q) = p.piece u f X q := by
  unfold piece tapeAt
  rw [p.box_move a h,p.supply_move u a]

lemma tapeAt_eq (u : Source E) (h : X ∈ p.plentiful) (i : ℕ) :
    insideTape (p.attachIndex (p.exterior X)) (p.sequence u X) i =
      p.tapeAt u X (p.anchor i X) := by
  funext k
  simp only [insideTape,attachIndex,p.anchor_exterior,
    p.sequence_at u (p.outside_site (p.is_selected h i)),tapeAt]

def score (u : Source E) (f : Cloud E → Cloud E) (X : Config E) :=
  ((p.exterior X,coins (p.sequence u X)),fun i => p.piece u f X (p.anchor i X))

lemma score_meas (u : Source E) {f : Cloud E → Cloud E} (mf : Measurable f) :
    Measurable (p.score u f) :=
  (p.exterior_meas.prodMk (coins_meas.comp (p.sequence_meas u))).prodMk
    (Measurable.of_eval fun i => p.piece_meas u mf measurable_id (p.anchor_meas i))

def mass (v : ℝ) := v * η.real (closedBall p.w r)
abbrev refLaw := onSet η (closedBall p.w r)

omit [BorelSpace E] [ProperSpace E] in
lemma mass_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ p.mass v := mul_nonneg hv measureReal_nonneg

variable [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η]

instance reference_probability : IsProbabilityMeasure p.refLaw :=
  PoissonGroups.Config.inside_probability p.ball_positive
    (isCompact_closedBall _ _).measure_lt_top.ne

omit [BorelSpace E] in
lemma mass_pos {v : ℝ} (hv : 0 < v) : 0 < p.mass v :=
  mul_pos hv (ENNReal.toReal_pos p.ball_positive (isCompact_closedBall _ _).measure_lt_top.ne)

end Layout
end Homogeneous
