module

public import CycleModel

@[expose] public section

/-!
# The aggregate circle phase on the central torus has Haar law
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]

lemma haar_of_shifts {ν : Measure S} [IsProbabilityMeasure ν] {f : S → UnitAddCircle}
    (mf : Measurable f)
    (r : ∀ z, ∃ g : S → S, MeasurePreserving g ν ν ∧ ∀ᵐ x ∂ν, f (g x) = f x + z) :
    MeasurePreserving f ν haar := by
  refine ⟨mf,?_⟩
  ext B m
  rw [Measure.map_apply mf m]
  let A := (fun p : S × UnitAddCircle => f p.1 + p.2) ⁻¹' B
  have a : MeasurableSet A := m.preimage ((mf.comp measurable_fst).add measurable_snd)
  have e (x : S) : haar (Prod.mk x ⁻¹' A) = haar B :=
    (measurePreserving_add_left haar (f x)).measure_preimage m.nullMeasurableSet
  have h (z : UnitAddCircle) : ν ((fun x => (x,z)) ⁻¹' A) = ν (f ⁻¹' B) := by
    obtain ⟨g,u,q⟩ := r z
    rw [← u.measure_preimage (m.preimage mf).nullMeasurableSet]
    apply measure_congr
    filter_upwards [q] with x hx
    exact (show f x + z ∈ B ↔ f (g x) ∈ B by rw [hx])
  have y := (Measure.prod_apply_symm (μ := ν) (ν := haar) a).symm.trans (Measure.prod_apply a)
  simpa only [h,e,lintegral_const,measure_univ,mul_one] using y

def phase (x : X p) := ∑ k, value x k

lemma phase_meas : Measurable (phase (p := p)) :=
  Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).comp (Coordinates.value_meas J)

lemma phase_rot (h : ZMod p) (x : X p) : phase (rot h x) = phase x :=
  Equiv.sum_comp (Equiv.addLeft (-h)) (value x)

lemma shift_on (z : V p) (x : X p) (i) (h : i ∈ J (label x)) :
    value (translate z x) i = value x i + z i := ite_eq_left h

lemma phase_trans (z : V p) {x : X p} (hx : label x = none) :
    phase (translate z x) = phase x + ∑ k, z k := by
  have e (i) : value (translate z x) i = value x i + z i :=
    shift_on _ _ _ (by simp [hx,J])
  simp only [phase,e,Finset.sum_add_distrib]

lemma phase_preserves (p : ℕ) [Fact p.Prime] :
    MeasurePreserving phase (Coordinates.comp J (none : L p)) haar := by
  apply haar_of_shifts phase_meas
  intro z
  let v : V p := fun i => if i = 0 then z else 0
  refine ⟨translate v,Coordinates.preserves J v _,?_⟩
  filter_upwards [Coordinates.support J (none : L p)] with x hx
  rw [phase_trans v hx]
  simp [v]

def gap (q : X p × X p) : ℝ :=
  if label q.1 = none ∧ label q.2 = none then turn (phase q.2 - phase q.1) else 0

lemma gap_meas : Measurable (gap (p := p)) := by
  have m : MeasurableSet {x : X p | label x = none} :=
    measurableSet_eq_fun (Coordinates.label_meas J) measurable_const
  exact Measurable.ite (m.prod m) (turn_measurable.comp
    ((phase_meas.comp measurable_snd).sub (phase_meas.comp measurable_fst))) measurable_const

lemma gap_trans (z : V p) (x y : X p) : gap (translate z x,translate z y) = gap (x,y) := by
  change (if label x = none ∧ label y = none then
    turn (phase (translate z y) - phase (translate z x)) else 0) = _
  by_cases t : label x = none ∧ label y = none
  · rw [ite_eq_left t,phase_trans _ t.2,phase_trans _ t.1,add_sub_add_right_eq_sub,gap,ite_eq_left t]
  exact (ite_eq_right t).trans (ite_eq_right t).symm

lemma gap_rot (h : ZMod p) (x y : X p) : gap (rot h x,rot h y) = gap (x,y) := by
  change (if shift h (label x) = none ∧ shift h (label y) = none then
    turn (phase (rot h y) - phase (rot h x)) else 0) = _
  simp only [gap,shift_eq,phase_rot]

end EquivariantThinning.Tori.Late.Cycle
