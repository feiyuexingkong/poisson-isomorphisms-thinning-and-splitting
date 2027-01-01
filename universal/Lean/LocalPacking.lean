module

public import LocalMarks

@[expose] public section

/-! # A measurable account of every site read by the product step -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

open Voronoi

abbrev Mixed (d : ℕ) := Data (Space d) × Process d × (ℕ → ℝ)

variable [IsProbabilityMeasure ν]

def unveil (ν : Measure (Process d)) [IsProbabilityMeasure ν] (t : Descriptor d) (u : ℝ) :=
  (packed (Process d)).sample (shape ν (observation d).measurable t) u

omit [NeZero d] in
theorem unveil_meas : Measurable (uncurry (unveil ν)) :=
  (packed (Process d)).ms.comp
    (((shape_meas ν _ (observation d).measurable).comp measurable_fst).prodMk measurable_snd)

def pack (ν : Measure (Process d)) [IsProbabilityMeasure ν] (v : Mixed d) : State d :=
  (v.1,(observation d).collect ν (atSite v.1) v.2)

theorem pack_meas : Measurable (pack ν) :=
  measurable_fst.prodMk ((observation d).collect_meas atSite_meas)

def allocated (v : Mixed d) : Prop :=
  ∀ z ∈ v.2.1.pts, ∃ i, z ∈ cell v.1.1 (numbered 0 v.1.1 i)

omit [NeZero d] in
theorem allocated_meas : MeasurableSet {v : Mixed d | allocated v} := by
  let B := {p : Mixed d × Space d | ∃ i, p.2 ∈ cell p.1.1.1 (numbered 0 p.1.1.1 i)}
  have m : MeasurableSet B := by
    unfold B
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun i => graph.preimage
      ((measurable_fst.fst.fst.prodMk
        ((numbered_meas 0).comp (measurable_fst.fst.fst.prodMk (measurable_const (a := i))))).prodMk
          measurable_snd)
  have e : {v : Mixed d | allocated v} = {v | ∃ z ∈ v.2.1.pts, (v,z) ∉ B}ᶜ := by
    ext v
    simp [allocated,B]
  rw [e]
  exact (point_exists (P := fun z => z ∉ B) measurable_snd.fst m.compl).compl

def unsealed (ν : Measure (Process d)) [IsProbabilityMeasure ν] (v : Mixed d) : Prop :=
  ∀ i, unveil ν (atSite v.1 i) ((pack ν v).2 i) = (view (atSite v.1 i) v.2.1,v.2.2 i)

omit [NeZero d] in
theorem compareAux {Ω : Type*} [MeasurableSpace Ω] {a : Ω → Descriptor d} {u : Ω → ℝ}
    {x : Ω → Process d} {v : Ω → ℝ} {f : Descriptor d → ℝ → Process d × ℝ}
    (ha : Measurable a) (hu : Measurable u) (hx : Measurable x) (hv : Measurable v)
    (hf : Measurable (uncurry f)) :
    MeasurableSet {p | f (a p) (u p) = (view (a p) (x p),v p)} := by
  have h₁ : Measurable fun p => f (a p) (u p) := hf.comp (ha.prodMk hu)
  have h₂ : Measurable fun p => (view (a p) (x p), v p) :=
    (view_meas.comp (ha.prodMk hx)).prodMk hv
  exact measurableSet_eq_fun h₁ h₂

omit [NeZero d] in
theorem compare {Ω : Type*} [MeasurableSpace Ω] {a : Ω → Descriptor d} {u : Ω → ℝ}
    {x : Ω → Process d} {v : Ω → ℝ}
    (ha : Measurable a) (hu : Measurable u) (hx : Measurable x) (hv : Measurable v) :
    MeasurableSet {p | unveil ν (a p) (u p) = (view (a p) (x p),v p)} := by
  exact compareAux (f := unveil ν) ha hu hx hv (unveil_meas (ν := ν))

theorem unsealed_meas : MeasurableSet {v : Mixed d | unsealed ν v} := by
  unfold unsealed
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact compare (ν := ν) (a := fun v : Mixed d => atSite v.1 i)
    (u := fun v => (pack ν v).2 i) (x := fun v => v.2.1) (v := fun v => v.2.2 i)
    ((measurable_pi_apply i).comp (atSite_meas.comp measurable_fst))
    ((measurable_pi_apply i).comp (pack_meas (ν := ν)).snd) measurable_snd.fst
    ((measurable_pi_apply i).comp measurable_snd.snd)

theorem mixed_good (P : Poisson volume r μ) (hr : 0 < r) (Q : Poisson volume b ν) :
    ∀ᵐ v ∂(μ.map data).prod (ν.prod (seeds ℕ)), allocated v ∧ unsealed ν v := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun v => allocated v ∧ unsealed ν v)
    (allocated_meas.inter unsealed_meas)).mpr
  filter_upwards [public_partition P hr Q] with w hw
  exact (Measure.quasiMeasurePreserving_fst.ae hw.covers).and
    ((observation d).unpack (μ := ν) (atSite w))

end UniversalPoisson.Local
