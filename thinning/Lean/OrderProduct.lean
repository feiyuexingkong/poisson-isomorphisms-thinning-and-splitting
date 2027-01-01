module

public import OrderMark

@[expose] public section

/-!
# Uniformity for every Borel test and independence of all strict prefixes
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Ordering
open Cube

variable {S : Type*} [MeasurableSpace S] {n : ℕ}
variable {ν : Measure S} [IsProbabilityMeasure ν] {G : Set (S ≃ᵐ S)}
variable {E : P n → Set (Fin n → S)} {v : (Fin n → S) → ℝ}

abbrev unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

lemma unit_cdf (t : ℝ) : unitLaw (Iic t) = ENNReal.ofReal (max 0 (min t 1)) := by
  rw [unitLaw,← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    Measure.restrict_apply measurableSet_Iic]
  have eq : Iic t ∩ Ioc (0:ℝ) 1 = Ioc 0 (max 0 (min t 1)) := by
    ext z
    by_cases h : 0 < z
    · simp [h,le_max_iff,le_min_iff,h.not_ge]
    · simp [h]
  rw [eq,Real.volume_Ioc,sub_zero]

lemma cell_map (o : Conditional ν G E v) (ρ : P n) {H : Set (Fin n → S)}
    (mh : MeasurableSet H) (bh : ∃ i, Blind i H) :
    ((iid ν n).restrict (E ρ ∩ H)).map v =
      ENNReal.ofReal ((iid ν n).real H / size n) • unitLaw := by
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply o.vmeas measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage o.vmeas),smul_apply,smul_eq_mul,unit_cdf]
  by_cases h : t < 0
  · have z : v ⁻¹' Iic t = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x ht => h.not_ge ((o.unit x).1.trans ht)
    rw [z,empty_inter,measure_empty,max_eq_left ((min_le_left _ _).trans h.le),
      ENNReal.ofReal_zero,mul_zero]
  · have lo : 0 ≤ min t 1 := le_min (not_lt.mp h) zero_le_one
    have eq : v ⁻¹' Iic t ∩ (E ρ ∩ H) = (E ρ ∩ {x | v x ≤ min t 1}) ∩ H := by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_ofPred_eq,le_min_iff,
        (o.unit x).2,and_true]
      exact and_left_comm.trans and_assoc.symm
    have q := congrArg ENNReal.ofReal (o.joint ρ _ lo (min_le_right _ _) H mh bh)
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at q
    rw [eq,q,max_eq_right lo, show min t 1 / size n * (iid ν n).real H =
      (iid ν n).real H / size n * min t 1 by ring, ENNReal.ofReal_mul
        (div_nonneg measureReal_nonneg (size_pos _).le)]

lemma cell_real (o : Conditional ν G E v) (ρ : P n) {H : Set (Fin n → S)}
    (mh : MeasurableSet H) (bh : ∃ i, Blind i H) {B : Set ℝ} (mb : MeasurableSet B) :
    (iid ν n).real ((E ρ ∩ v ⁻¹' B) ∩ H) =
      (iid ν n).real H / size n * unitLaw.real B := by
  have e := congrArg (fun μ : Measure ℝ => μ.real B) (cell_map o ρ mh bh)
  simp only [measureReal_def,Measure.map_apply o.vmeas mb,
    Measure.restrict_apply (mb.preimage o.vmeas),smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg (size_pos n).le)] at e
  rw [inter_assoc,inter_left_comm]
  exact e

def selected (i : Fin n) (y : Mark S n) := (take i.isLt.le y.1,y.2.1)

lemma selected_meas (i : Fin n) : Measurable (selected (S := S) i) :=
  ((Measurable.of_eval (fun j => measurable_pi_apply (Fin.castLE i.isLt.le j))).comp
    measurable_fst).prodMk measurable_snd.fst

theorem mark_product (o : Conditional ν G E v) (d : S) (i : Fin n) :
    (iid ν n).map (selected i ∘ sortMark E v d) = (iid ν i).prod unitLaw := by
  symm
  apply Measure.prod_eq
  intro A B ha hb
  have g : Measurable (selected (S := S) i ∘ sortMark E v d) :=
    (selected_meas i).comp (sort_meas o d)
  rw [Measure.map_apply g (ha.prod hb)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_mul]
  change (iid ν n).real (sortMark E v d ⁻¹' selected i ⁻¹' (A ×ˢ B)) =
    (iid ν i).real A * unitLaw.real B
  rw [sortMark,patch_real (f := tagged v) o.unique o.meas
    (fun ρ => (meas_perm ρ).prodMk (o.vmeas.prodMk measurable_const)) _ o.full
    ((ha.prod hb).preimage (selected_meas i))]
  have step (ρ : P n) :
      (iid ν n).real (E ρ ∩ tagged v ρ ⁻¹' selected i ⁻¹' (A ×ˢ B)) =
        (iid ν i).real A / size n * unitLaw.real B := by
    have eq : E ρ ∩ tagged v ρ ⁻¹' selected i ⁻¹' (A ×ˢ B) =
        (E ρ ∩ v ⁻¹' B) ∩ initial i ρ ⁻¹' A := by
      ext x
      change _ ∧ (initial i ρ x ∈ A ∧ v x ∈ B) ↔ (_ ∧ v x ∈ B) ∧ initial i ρ x ∈ A
      exact and_assoc.symm.trans and_right_comm
    rw [eq,cell_real o ρ (ha.preimage (meas_initial _ _)) ⟨_,initial_blind i ρ A⟩ hb,
      (mp_initial ν i ρ).measureReal_preimage ha.nullMeasurableSet]
  simp only [step,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change size n * (_ / size n * _) = _
  rw [← mul_assoc,mul_div_cancel₀ _ (size_pos _).ne']

end Ordering
end EquivariantThinning
