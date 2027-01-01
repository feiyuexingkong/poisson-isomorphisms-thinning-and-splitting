module

public import AnchorBorel

@[expose] public section

/-! # Joint measurability of the selected sites, labels and exterior -/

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
variable [BorelSpace E] [ProperSpace E] {T : Type*} [MeasurableSpace T]
    {f : T → Config E} {a b : T → E}

lemma separated_meas (mf : Measurable f) (ma : Measurable a) :
    MeasurableSet {t | p.separated (f t) (a t)} := by
  have m := Config.point_exists (P := fun u : T × E => p.raw (f u.1) u.2 ∧
    dist u.2 (a u.1) ≤ 2*p.b ∧ u.2 ≠ a u.1) mf
    ((p.raw_meas (mf.comp measurable_fst) measurable_snd).inter
      ((measurableSet_le (measurable_snd.dist (ma.comp measurable_fst)) measurable_const).inter
        (measurableSet_eq_fun measurable_snd (ma.comp measurable_fst)).compl))
  convert (p.raw_meas mf ma).inter m.compl using 1
  ext t
  simp [separated]

lemma selected_meas (mf : Measurable f) (ma : Measurable a) :
    MeasurableSet {t | p.selected (f t) (a t)} := by
  have h : Measurable (fun u : T × E => dist u.2 (p.center (f u.1) (a u.1))) :=
    measurable_snd.dist ((p.center_meas mf ma).comp measurable_fst)
  have m := Config.point_exists (P := fun u : T × E => u.2 ∈ p.guard (f u.1) (a u.1) ∧
    u.2 ∉ p.hole (f u.1) (a u.1)) mf
    ((measurableSet_le h measurable_const).inter (measurableSet_le h measurable_const).compl)
  convert (p.separated_meas mf ma).inter m.compl using 1
  ext t
  simp [selected]

lemma sites_meas : Measurable p.sites :=
  Config.variable_cut (A := fun X => {q | p.selected X q}) measurable_id
    (p.selected_meas measurable_fst measurable_snd)

lemma area_meas (mf : Measurable f) (ma : Measurable a) :
    MeasurableSet {t | a t ∈ p.openArea (f t)} := by
  have h : Measurable (fun u : T × E => dist (a u.1) (p.center (f u.1) u.2)) :=
    (ma.comp measurable_fst).dist (p.center_meas (mf.comp measurable_fst) measurable_snd)
  have m := Config.point_exists (P := fun u : T × E => a u.1 ∈ p.hole (f u.1) u.2)
    (p.sites_meas.comp mf) (measurableSet_le h measurable_const)
  convert m.compl using 1
  ext t
  simp [openArea,is_site]

lemma exterior_meas : Measurable p.exterior :=
  Config.variable_cut (A := p.openArea) measurable_id (p.area_meas measurable_fst measurable_snd)

def label (X : Config E) (q : E) :=
  embeddingReal E ((chart (F := F) X q).symm (p.extra X q))

lemma label_meas (mf : Measurable f) (ma : Measurable a) :
    Measurable (fun t => p.label (f t) (a t)) :=
  (measurable_embeddingReal E).comp (reverse_meas F mf ma (p.extra_meas mf ma))

lemma label_agree (h : p.raw X q) (e : Agree q p.R X Y) :
    p.label X q = p.label Y q := by rw [label,label,p.chart_agree e,p.extra_agree h e]

lemma label_stable (h : p.selected X q) (e : p.Edits X Y) :
    p.label X q = p.label Y q :=
  p.label_agree h.1.1 (p.unchanged e (Or.inl h.1.1))

omit [BorelSpace E] [ProperSpace E] in
lemma region_eq (X : Config E) (q : E) :
    region (closedBall p.w r) (chart (F := F) X q) = p.hole X q :=
  region_ball _ _ _

end Layout
end Homogeneous
