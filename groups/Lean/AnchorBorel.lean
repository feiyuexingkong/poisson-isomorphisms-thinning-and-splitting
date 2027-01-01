module

public import AnchorStability

@[expose] public section

/-! # Borel tests and the distinguished extra point of a frame -/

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

lemma near_meas (F : FrameFamily S) (mf : Measurable f) (ma : Measurable a) :
    Measurable (fun t => near (F := F) (f t) (a t)) :=
  variable_cut (A := fun t => closedBall (a t) F.u) mf
    (measurableSet_le (measurable_snd.dist (ma.comp measurable_fst)) measurable_const)

lemma forward_meas (F : FrameFamily S) (mf : Measurable f) (ma : Measurable a)
    (mb : Measurable b) : Measurable (fun t => chart (F := F) (f t) (a t) (b t)) :=
  F.forward.comp ((near_meas F mf ma).prodMk mb)

lemma reverse_meas (F : FrameFamily S) (mf : Measurable f) (ma : Measurable a)
    (mb : Measurable b) : Measurable (fun t => (chart (F := F) (f t) (a t)).symm (b t)) :=
  F.reverse.comp ((near_meas F mf ma).prodMk mb)

lemma center_meas (mf : Measurable f) (ma : Measurable a) :
    Measurable (fun t => p.center (f t) (a t)) :=
  forward_meas F mf ma measurable_const

lemma witness_meas (mf : Measurable f) (ma : Measurable a) (mb : Measurable b) :
    MeasurableSet {t | p.witness (f t) (a t) (b t)} :=
  (Config.mem_graph.preimage (mf.prodMk mb)).inter
    ((measurableSet_lt measurable_const (mb.dist ma)).inter
      (measurableSet_le (mb.dist ma) measurable_const))

def uniqueWitness (X : Config E) (q z : E) :=
  p.witness X q z ∧ ∀ y, p.witness X q y → y = z

lemma uniqueWitness_meas (mf : Measurable f) (ma : Measurable a) (mb : Measurable b) :
    MeasurableSet {t | p.uniqueWitness (f t) (a t) (b t)} := by
  have m := Config.point_exists (P := fun u : T × E =>
    p.witness (f u.1) (a u.1) u.2 ∧ u.2 ≠ b u.1) mf
    ((p.witness_meas (mf.comp measurable_fst) (ma.comp measurable_fst) measurable_snd).inter
      (measurableSet_eq_fun measurable_snd (mb.comp measurable_fst)).compl)
  convert (p.witness_meas mf ma mb).inter m.compl using 1
  ext t
  simp only [uniqueWitness,mem_inter_iff,mem_compl_iff,mem_ofPred_eq,not_exists,not_and,not_not]
  exact and_congr_right fun _ => ⟨fun h y _ => h y,fun h y hy => h y hy.1 hy⟩

theorem choose_extra :
    ∃ u : Config E × E → E, Measurable u ∧
      ∀ t z, p.uniqueWitness t.1 t.2 z → u t = z := by
  have : Nonempty E := ⟨S.o⟩
  exact pick_unique (R := fun (t : Config E × E) z => p.uniqueWitness t.1 t.2 z)
    (p.uniqueWitness_meas measurable_fst.fst measurable_fst.snd measurable_snd)
    (fun _ _ _ h k => k.2 _ h.1)

def extra (X : Config E) (q : E) := p.choose_extra.choose (X,q)

lemma extra_meas (mf : Measurable f) (ma : Measurable a) :
    Measurable (fun t => p.extra (f t) (a t)) :=
  p.choose_extra.choose_spec.1.comp (mf.prodMk ma)

lemma extra_spec (h : p.raw X q) : p.uniqueWitness X q (p.extra X q) := by
  obtain ⟨z,hz⟩ := h.2.2
  have e : p.extra X q = z := p.choose_extra.choose_spec.2 _ _ hz
  rwa [e]

lemma extra_agree (h : p.raw X q) (e : Agree q p.R X Y) : p.extra X q = p.extra Y q :=
  (p.extra_spec ((p.raw_agree e).mp h)).2 _ ((p.witness_agree e _).mp (p.extra_spec h).1)

lemma raw_meas (mf : Measurable f) (ma : Measurable a) :
    MeasurableSet {t | p.raw (f t) (a t)} := by
  have h := Config.point_exists (P := fun u : T × E =>
    p.uniqueWitness (f u.1) (a u.1) u.2) mf
    (p.uniqueWitness_meas (mf.comp measurable_fst) (ma.comp measurable_fst) measurable_snd)
  have m : MeasurableSet {t | ∃! z, p.witness (f t) (a t) z} := by
    convert h using 1
    ext t
    exact ⟨fun ⟨z,hz⟩ => ⟨z,hz.1.1,hz⟩,fun ⟨z,_,hz⟩ => ⟨z,hz⟩⟩
  exact (F.borel.preimage (near_meas F mf ma)).inter
    ((measurableSet_eq_fun (forward_meas F mf ma (measurable_const (a := S.o))) ma).inter m)

end Layout
end Homogeneous
