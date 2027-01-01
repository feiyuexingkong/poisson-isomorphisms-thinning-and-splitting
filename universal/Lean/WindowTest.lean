module

public import PointQuantifiers

@[expose] public section

/-!
# Upgrading an almost-sure local rule to arbitrary completions

Use a fixed reference exterior. Accept a finite observation when the
readout is constant for almost every reference completion. Agreement
of the inputs then preserves the first accepted observation, even if
one of the inputs is exceptional for every law under consideration.
-/
open MeasureTheory Filter Function Set
noncomputable section
namespace UniversalPoisson.Windows

variable {Ω I D : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace D]
    {ν μ : Measure Ω} {X : ℕ → Ω → I} (W : Windows X ν) {f : Ω → D}

def fixes (W : Windows X ν) (f : Ω → D) (n : ℕ) (u : I) (v : D) : Prop :=
  ∀ᵐ z ∂ν, f (W.put n (u,z)) = v

variable [IsProbabilityMeasure ν] [StandardBorelSpace D] (mf : Measurable f)

include mf in
theorem fixes_meas (n : ℕ) : MeasurableSet {p : I × D | W.fixes f n p.1 p.2} := by
  have m : MeasurableSet {p : (I × D) × Ω | f (W.put n (p.1.1,p.2)) = p.1.2} :=
    measurableSet_eq_fun (mf.comp ((W.measurable_put n).comp
      (measurable_fst.fst.prodMk measurable_snd))) measurable_fst.snd
  have e : {p : I × D | W.fixes f n p.1 p.2} =
      {p : I × D | ν {z | f (W.put n (p.1,z)) = p.2} = 1} := by
    ext p
    exact ae_iff_prob_eq_one
      (measurableSet_setOfPred.mp (m.preimage (measurable_const (a := p) |>.prodMk measurable_id)))
  rw [e]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left m) measurable_const

omit [StandardBorelSpace D] [MeasurableSpace D] in
theorem unique_fix (f : Ω → D) (n : ℕ) (u : I) (v w : D)
    (a : W.fixes f n u v) (b : W.fixes f n u w) : v = w := by
  obtain ⟨_,l,h⟩ := (a.and b).exists
  exact l.symm.trans h

variable [StandardBorelSpace I] [Nonempty D]

def tests (W : Windows X ν) (mf : Measurable f) (n : ℕ) :=
  (pick_unique (R := W.fixes f n) (W.fixes_meas mf n) (W.unique_fix f n)).choose

theorem tests_meas (n : ℕ) : Measurable (W.tests mf n) :=
  (pick_unique (R := W.fixes f n) (W.fixes_meas mf n) (W.unique_fix f n)).choose_spec.1

theorem tests_eq (n : ℕ) (u : I) (v : D) (a : W.fixes f n u v) : W.tests mf n u = v :=
  (pick_unique (R := W.fixes f n) (W.fixes_meas mf n) (W.unique_fix f n)).choose_spec.2 _ _ a

def success (W : Windows X ν) (f : Ω → D) (n : ℕ) : Set I :=
  {u | ∃ v, W.fixes f n u v}

omit [Nonempty D] in
include mf in
theorem success_meas (n : ℕ) : MeasurableSet (W.success f n) :=
  unique_graph (R := W.fixes f n) (W.fixes_meas mf n) (W.unique_fix f n)

theorem passed (n : ℕ) :
    ∀ᵐ x ∂ν, X n x ∈ W.success f n → f x = W.tests mf n (X n x) := by
  let R := fun x => X n x ∈ W.success f n → f x = W.tests mf n (X n x)
  have a : MeasurableSet {x | R x} :=
    ((W.success_meas mf n).preimage (W.cut n)).imp
      (measurableSet_eq_fun mf ((W.tests_meas mf n).comp (W.cut n)))
  have m : Measurable (W.splice n) := (W.measurable_put n).comp
    ((W.cut n).prodMap (measurable_id (α := Ω)))
  have e : (ν.prod ν).map (W.splice n) = ν := by
    change (ν.prod ν).map (W.put n ∘ Prod.map (X n) id) = ν
    rw [← Measure.map_map (W.measurable_put n) ((W.cut n).prodMap (measurable_id (α := Ω))),
      ← Measure.map_prod_map ν ν (W.cut n) measurable_id,Measure.map_id,W.resample]
  change ∀ᵐ x ∂ν, R x
  rw [← e,ae_map_iff m.aemeasurable a]
  apply (Measure.ae_prod_iff_ae_ae (p := fun z => R (W.splice n z)) (a.preimage m)).mpr
  refine Eventually.of_forall fun x => ?_
  by_cases h : X n x ∈ W.success f n
  · obtain ⟨v,hv⟩ := h
    filter_upwards [show ∀ᵐ z ∂ν, f (W.put n (X n x,z)) = v from hv] with z hz
    unfold R splice
    rw [W.agree n n le_rfl,W.tests_eq mf n _ v hv]
    exact fun _ => hz
  exact Eventually.of_forall fun z => by
    unfold R splice
    rw [W.agree n n le_rfl]
    exact fun l => (h l).elim

end UniversalPoisson.Windows
