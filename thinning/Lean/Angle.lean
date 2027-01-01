module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The unit circle

Angles lie in (0,1]. The two directed angles of a pair add to at
least one, including at coincident points. Strict tests in opposite
directions therefore never select both endpoints.
-/
open MeasureTheory Set Filter
noncomputable section
namespace EquivariantThinning
namespace Tori

def haar : Measure UnitAddCircle := volume

instance : IsProbabilityMeasure haar := ⟨UnitAddCircle.measure_univ⟩
instance : NullSingletonClass haar := by unfold haar; infer_instance
instance : Measure.IsAddHaarMeasure haar := by unfold haar; infer_instance

def turn (x : UnitAddCircle) : ℝ := AddCircle.equivIoc 1 0 x

lemma turn_measurable : Measurable turn :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIoc 1 0).measurable

lemma turn_back (x : UnitAddCircle) : (turn x : UnitAddCircle) = x :=
  AddCircle.coe_equivIoc

lemma turn_pos (x : UnitAddCircle) : 0 < turn x :=
  (AddCircle.equivIoc 1 0 x).property.1

lemma turn_opposite (x : UnitAddCircle) : 1 ≤ turn x + turn (-x) := by
  have p := add_pos (turn_pos x) (turn_pos (-x))
  by_contra! l
  apply p.ne'
  apply (AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨p.le,l⟩).mp
  rw [AddCircle.coe_add,turn_back,turn_back,add_neg_cancel]

lemma turn_diffuse (t : ℝ) : ∀ᵐ y ∂haar, turn y ≠ t := by
  simp only [ae_iff,not_not]
  refine measure_mono_null ?_ (measure_singleton (t : UnitAddCircle))
  intro y h
  change turn y = t at h
  rw [← h,turn_back]
  exact rfl

lemma turn_uniform {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    haar.real {y | turn y < t} = t := by
  let B := {y | turn y < t}
  have m : MeasurableSet B := measurableSet_lt turn_measurable measurable_const
  have p := UnitAddCircle.measurePreserving_mk 0
  have e : (QuotientAddGroup.mk ⁻¹' B) ∩ Ioc 0 ((0:ℝ) + 1) = Ioo 0 t := by
    ext x
    constructor
    · rintro ⟨h,hx⟩
      change turn (x : UnitAddCircle) < t at h
      unfold turn at h
      rw [AddCircle.equivIoc_coe_eq hx] at h
      exact ⟨hx.1,h⟩
    · rintro ⟨h,k⟩
      have hx : x ∈ Ioc 0 ((0:ℝ)+1) := ⟨h,by linarith⟩
      refine ⟨?_,hx⟩
      change turn (x : UnitAddCircle) < t
      unfold turn
      rw [AddCircle.equivIoc_coe_eq hx]
      exact k
  change (volume B).toReal = t
  rw [← p.measure_preimage m.nullMeasurableSet,
    Measure.restrict_apply (m.preimage p.measurable),e,Real.volume_Ioo,sub_zero,
    ENNReal.toReal_ofReal lo]

end Tori
end EquivariantThinning
