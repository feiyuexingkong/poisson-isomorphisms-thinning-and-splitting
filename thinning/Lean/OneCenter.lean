module

public import SlideAngle

@[expose] public section

/-!
# An exact invariant coin conditionally uniform given all surviving circle points
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]
open Family Counts TV CircleRows
namespace Density
variable (D : Density)

lemma invariant_slice {ν : Measure S} [IsProbabilityMeasure ν] {f : S → UnitAddCircle}
    (mf : Measurable f) {A : Set S} (m : MeasurableSet A)
    (r : ∀ z, ∃ g : S → S, MeasurePreserving g ν ν ∧
      (∀ x, g x ∈ A ↔ x ∈ A) ∧ ∀ᵐ x ∂ν, f (g x) = f x + z)
    {B : Set UnitAddCircle} (b : MeasurableSet B) :
    ν.real (f ⁻¹' B ∩ A) = haar.real B * ν.real A := by
  let V := (fun p : S × UnitAddCircle => f p.1 + p.2) ⁻¹' B ∩ Prod.fst ⁻¹' A
  have a : MeasurableSet V :=
    (b.preimage ((mf.comp measurable_fst).add measurable_snd)).inter (m.preimage measurable_fst)
  have e (x : S) : haar (Prod.mk x ⁻¹' V) = A.indicator (fun _ => haar B) x := by
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h,show Prod.mk x ⁻¹' V = (fun y => f x + y) ⁻¹' B by ext; simp [V,h]]
      exact (measurePreserving_add_left haar (f x)).measure_preimage b.nullMeasurableSet
    simp [Set.indicator_of_notMem h,show Prod.mk x ⁻¹' V = ∅ by ext; simp [V,h]]
  have h (z : UnitAddCircle) :
      ν ((fun x => (x,z)) ⁻¹' V) = ν (f ⁻¹' B ∩ A) := by
    obtain ⟨g,u,s,q⟩ := r z
    rw [← u.measure_preimage ((b.preimage mf).inter m).nullMeasurableSet]
    apply measure_congr
    filter_upwards [q] with x hx
    simp only [mem_preimage,mem_inter_iff,V,s,hx]
  have y := (Measure.prod_apply_symm (μ := ν) (ν := haar) a).symm.trans (Measure.prod_apply a)
  simp only [h,e,lintegral_const,measure_univ,mul_one,lintegral_indicator m,
    Measure.restrict_apply_univ] at y
  rw [measureReal_def,y,ENNReal.toReal_mul,measureReal_def,measureReal_def]

open Rounding

lemma length_add (z : Vec p) : CircleRows.length (duplicate z none) = CircleRows.length z + 1 := by
  simp [CircleRows.length,duplicate,Finset.sum_add_distrib]

lemma one_core_law (z : Vec p) (u : z none = 0) (h : 1 ≤ CircleRows.length z)
    {t : ℝ} (l : 0 ≤ t) (r : t ≤ 1)
    {B : Set (Cloud (X p))} (m : MeasurableSet B) :
    (D.conditionalLaw (duplicate z none)).real
      ({C | turn (D.relative C) < t} ∩ D.outside ⁻¹' B) =
      t * (D.conditionalLaw z).real B := by
  have e : duplicate z none none = 1 := by simp [duplicate,u]
  have f : 2 ≤ CircleRows.length (duplicate z none) := by
    rw [length_add]
    exact Nat.succ_le_succ h
  have q := D.outside_law z u
  have v : ∀ w, ∃ g : Cloud (X p) → Cloud (X p),
      MeasurePreserving g (D.conditionalLaw (duplicate z none)) (D.conditionalLaw (duplicate z none)) ∧
      (∀ C, g C ∈ D.outside ⁻¹' B ↔ C ∈ D.outside ⁻¹' B) ∧
      ∀ᵐ C ∂D.conditionalLaw (duplicate z none), D.relative (g C) = D.relative C + w := by
    intro w
    obtain ⟨s,d⟩ := D.shift_rel e f w
    exact ⟨_,D.slide_preserving _ s,fun _ => by simp [D.outside_slide],d⟩
  have k := invariant_slice (D.relative_meas p) (m.preimage q.measurable) v
    (measurableSet_lt turn_measurable (measurable_const (a := t)))
  rw [turn_uniform l r,q.measureReal_preimage m.nullMeasurableSet] at k
  exact k

lemma uniform_sublevel {t : ℝ} (l : 0 ≤ t) (r : t ≤ 1) : unitLaw.real (Iio t) = t := by
  have e : Iio t ∩ Icc (0:ℝ) 1 = Ico 0 t := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans r⟩⟩
  rw [unitLaw,measureReal_def,Measure.restrict_apply measurableSet_Iio,e,Real.volume_Ico,
    sub_zero,ENNReal.toReal_ofReal l]

end Density
end EquivariantThinning.Tori.Late.Cycle
