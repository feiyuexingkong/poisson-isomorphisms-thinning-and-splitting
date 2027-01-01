module

public import ClusterRule

@[expose] public section

/-! # Measurability of all recognized tuples and of the set of centers -/
open MeasureTheory Set Function Metric
noncomputable section
namespace UniversalPoisson.Clusters
open Config Frames Sites

variable {d : ℕ}

theorem recognized_meas :
    MeasurableSet {w : Process d × Tuple d | Recognized w.1.pts w.2} := by
  let S (w : (Process d × Tuple d) × Space d) :=
    w.2 ∉ range w.1.2 ∧ ∃ i, dist w.2 (w.1.2 i) ≤ 40
  have a : MeasurableSet {w : Process d × Tuple d | ∀ i, w.2 i ∈ w.1.pts} := by
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    have m : Measurable (fun w : Process d × Tuple d => (w.1,w.2 i)) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact (mem_graph (E := Space d)).preimage m
  have b : MeasurableSet {w | S w} := by
    have b1 : MeasurableSet {w : (Process d × Tuple d) × Space d | ∃ i, w.1.2 i = w.2} := by
      rw [ofPred_exists]
      apply MeasurableSet.iUnion
      intro i
      exact measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst.snd) measurable_snd
    have b2 : MeasurableSet {w : (Process d × Tuple d) × Space d | ∃ i, dist w.2 (w.1.2 i) ≤ 40} := by
      rw [ofPred_exists]
      apply MeasurableSet.iUnion
      intro i
      exact measurableSet_le
        (measurable_snd.dist ((measurable_pi_apply i).comp measurable_fst.snd)) measurable_const
    exact b1.compl.inter b2
  have e : {w : Process d × Tuple d | Recognized w.1.pts w.2} =
      {w | Good w.2} ∩ {w | ∀ i, w.2 i ∈ w.1.pts} ∩ {w | ∃ z ∈ w.1.pts, S (w,z)}ᶜ := by
    ext w
    refine ⟨fun h => ⟨⟨h.good,h.inside⟩,?_⟩,fun h => ⟨h.1.1,h.1.2,?_⟩⟩
    · rintro ⟨z,hz,nz,i,hi⟩
      exact nz (h.isolated z hz i hi)
    · intro z hz i hi
      by_contra hn
      exact h.2 ⟨z,hz,hn,i,hi⟩
  rw [e]
  exact ((good_open.measurableSet.preimage measurable_snd).inter a).inter
    (point_exists (P := S) measurable_fst b).compl

variable [NeZero d]

theorem candidates_meas : Measurable (candidates (d := d)) := by
  apply measurable_generateFrom (s := generators (Space d))
  rintro _ ⟨B,hb,_,rfl⟩
  let R (w : Process d × Tuple d) := Recognized w.1.pts w.2 ∧ center w.2 ∈ B
  have m := tuple_exists (P := R) measurable_id
    (recognized_meas.inter (hb.preimage (center_meas.comp measurable_snd)))
  have e : candidates ⁻¹' miss B =
      {x : Process d | ∃ p : Tuple d, (∀ i, p i ∈ x.pts) ∧ R (x,p)}ᶜ := by
    ext x
    rw [mem_preimage,in_miss,eq_empty_iff_forall_notMem]
    constructor
    · rintro h ⟨p,_,a,c⟩
      exact h _ ⟨⟨p,a,rfl⟩,c⟩
    · rintro h _ ⟨⟨p,a,rfl⟩,c⟩
      exact h ⟨p,a.inside,a,c⟩
  rw [e]
  exact m.compl

def realized (d : ℕ) [NeZero d] : (rule d).Realized :=
  ⟨candidates,candidates_meas,fun _ => rfl⟩

end UniversalPoisson.Clusters
