module

public import RetainedCloud
public import ChannelSplit

@[expose] public section

/-!
# Active-coordinate cuts tested on every Borel subset of the seed interval
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late
open Cube EquivariantThinning.Ordering Repair

variable {I S : Type*} [Fintype I] [MeasurableSpace S] {n : ℕ}
variable (F : Family I S)

variable {F} {l : Fin n → I} {u : (Fin n → S) → ℝ} {H : Set (Fin n → S)} {i : Fin n}

lemma active_mark [MeasurableEq S] (r : F.ActiveUniform l u) (m : MeasurableSet H)
    (e : F.Active l i) (d : Blind i H) :
    ((iid F.law n).restrict (F.cell l ∩ H)).map u =
      (iid F.law n) (F.cell l ∩ H) • unitLaw := by
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply r.meas measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage r.meas),smul_apply,smul_eq_mul,unit_cdf]
  by_cases h : t < 0
  · have z : u ⁻¹' Iic t = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x ht => h.not_ge ((r.unit x).1.trans ht)
    rw [z,empty_inter,measure_empty,max_eq_left ((min_le_left _ _).trans h.le),
      ENNReal.ofReal_zero,mul_zero]
  · have lo : 0 ≤ min t 1 := le_min (not_lt.mp h) zero_le_one
    have eq : u ⁻¹' Iic t ∩ (F.cell l ∩ H) = ({x | u x ≤ min t 1} ∩ F.cell l) ∩ H := by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_ofPred_eq,le_min_iff,
        (r.unit x).2,and_true,and_assoc]
    have q := congrArg ENNReal.ofReal (r.row_law lo (min_le_right _ _) m e d)
    simp only [measureReal_def,ENNReal.ofReal_mul lo,ENNReal.ofReal_toReal (measure_ne_top _ _)] at q
    rw [eq,q,max_eq_right lo,mul_comm]

lemma active_test [MeasurableEq S] (r : F.ActiveUniform l u) {A : Set ℝ} (a : MeasurableSet A)
    (m : MeasurableSet H) (e : F.Active l i) (d : Blind i H) :
    (iid F.law n).real (F.cell l ∩ (u ⁻¹' A ∩ H)) =
      unitLaw.real A * (iid F.law n).real (F.cell l ∩ H) := by
  have q := congrArg (fun μ : Measure ℝ => μ.real A) (active_mark r m e d)
  rw [inter_left_comm,mul_comm]
  simpa only [measureReal_def,Measure.map_apply r.meas a,Measure.restrict_apply
    (a.preimage r.meas),smul_apply,smul_eq_mul,ENNReal.toReal_mul] using q

end EquivariantThinning.Tori.Late
