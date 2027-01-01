module

public import DeletedChoice

@[expose] public section

/-!
# The joint product measure with an independent uniform variable
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

namespace Source

variable {F} {m : ℕ} (R : F.Source m)

variable [MeasurableEq S]

lemma clip {z : ℝ} (l : 0 < z) (b : z ≤ 1) (t : ℝ) :
    z ≤ t ↔ z ∈ Ioc 0 (max 0 (min t 1)) := by
  simp [l,le_max_iff,le_min_iff,l.not_ge,b]

lemma clip_set (t : ℝ) : Iic t ∩ Ioc (0:ℝ) 1 = Ioc 0 (max 0 (min t 1)) := by
  ext z
  by_cases h : 0 < z
  · simp [h,le_max_iff,le_min_iff,h.not_ge]
  · simp [h]

lemma residual_law {A : Set (Fin m → S)} (a : MeasurableSet A) :
    ((iid F.law (m+1)).restrict (R.Y ⁻¹' A)).map R.V =
      (iid F.law m) A • (volume.restrict (Ioc (0:ℝ) 1)) := by
  apply Measure.ext_of_Iic
  intro t
  let s := max 0 (min t 1)
  have lo : 0 ≤ s := le_max_left _ _
  have hi : s ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have e : R.V ⁻¹' Iic t ∩ R.Y ⁻¹' A =ᵐ[iid F.law (m+1)]
      {x | R.V x ∈ Ioc 0 s ∧ R.Y x ∈ A} := by
    filter_upwards [R.pos_ae] with x hx
    exact and_congr (clip hx (R.unit x).2 t) Iff.rfl
  rw [Measure.map_apply R.V_meas measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage R.V_meas),measure_congr e,
    smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Iic,clip_set,Real.volume_Ioc,sub_zero]
  have q := congrArg ENNReal.ofReal (R.joint a lo hi)
  simp only [measureReal_def,ENNReal.ofReal_mul lo,ENNReal.ofReal_toReal (measure_ne_top _ _)] at q
  exact q.trans (mul_comm _ _)

theorem ordered_product :
    (iid F.law (m+1)).map R.decision =
      (iid F.law m).prod (volume.restrict (Ioc (0:ℝ) 1)) := by
  symm
  apply Measure.prod_eq
  intro A B a b
  have h := congrArg (fun ν : Measure ℝ => ν B) (R.residual_law a)
  change Measure.map R.V _ B = _ at h
  rw [Measure.map_apply R.V_meas b,Measure.restrict_apply (b.preimage R.V_meas),
    inter_comm,smul_apply,smul_eq_mul] at h
  rw [Measure.map_apply R.decision_meas (a.prod b)]
  exact h

theorem unordered_product :
    (iid F.law (m+1)).map (fun x => (R.eraseOne x,R.V x)) =
      ((iid F.law m).map sample).prod (volume.restrict (Ioc (0:ℝ) 1)) := by
  have e : (fun x => (R.eraseOne x,R.V x)) =ᵐ[iid F.law (m+1)]
      Prod.map sample (id (α := ℝ)) ∘ R.decision := by
    filter_upwards [R.pos_ae] with x h
    exact Prod.ext (ite_eq_left h) rfl
  rw [Measure.map_congr e,← Measure.map_map (measurable_sample.prodMap measurable_id)
    R.decision_meas,R.ordered_product,← Measure.map_prod_map _ _ measurable_sample measurable_id,
    Measure.map_id]

end Source

end Family
end Tori
end EquivariantThinning
