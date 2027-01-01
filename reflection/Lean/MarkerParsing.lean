module

public import MarkerDensity
public import PalmParsing
public import CodeNoise

@[expose] public section

/-! # Palm parsing of a symmetric four-gap pattern and its marked copy -/

open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Marker

open RenewalSymmetry.Segment (Piece mk_meas front drop front_meas drop_meas product
  iid finite Colors select_meas halves combine halves_iid halves_meas combine_iid
  backward backward_meas backward_twice turn turn_preserves sigma_meas relabel reflected
  offset accumulated acc_step offset_step offset_zero offset_mono cover stitch stitch_point
  stitch_meas stitch_roll stitch_pos duration duration_meas mirror )


open RenewalSymmetry.Palm
open RenewalSymmetry.Palm.Line (Parsing rev pointed roll)
open UniversalPoisson.Codes
open RenewalSymmetry.Segment (relabel_meas marked)
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {L R : Set E}

theorem parsing (c : Colors μ L R) : Parsing μ (law μ L R) (boundary L R) id := by
  let := law_prob c
  refine ⟨boundary_meas c.left c.right,boundary_ne c,⟨2,?_⟩,?_,?_,exact_boundaries c⟩
  · intro x y e
    change ((x (-1) ∈ L ∧ x (-2) ∈ R) ∧ x 0 ∈ L ∧ x 1 ∈ R) ↔
      ((y (-1) ∈ L ∧ y (-2) ∈ R) ∧ y 0 ∈ L ∧ y 1 ∈ R)
    rw [e (-1) (by constructor <;> norm_num), e (-2) (by constructor <;> norm_num),
      e 0 (by constructor <;> norm_num), e 1 (by constructor <;> norm_num)]
  · intro x
    change ((x 0 ∈ L ∧ x 1 ∈ R) ∧ x (-1) ∈ L ∧ x (-2) ∈ R) ↔
      ((x (-1) ∈ L ∧ x (-2) ∈ R) ∧ x 0 ∈ L ∧ x 1 ∈ R)
    exact and_comm
  · have e := stitch_preserves c
    unfold palm at e
    rw [pointed,Palm.normalize,Measure.restrict_apply_univ]
    exact e

variable {F : Type*} [MeasurableSpace F] {ν : Measure F} [IsProbabilityMeasure ν]
    {L' R' : Set F} {f : E → F}
omit [IsProbabilityMeasure μ] in
theorem relabel_law (c : Colors ν L' R') (m : MeasurePreserving f μ ν) :
    MeasurePreserving (relabel f) (law μ (f ⁻¹' L') (f ⁻¹' R')) (law ν L' R') := by
  have z := relabel_meas m.measurable
  refine ⟨z,?_⟩
  ext A h
  rw [Measure.map_apply z h,law,law,
    Measure.sum_apply _ (z h),Measure.sum_apply _ h]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (mk_meas n) (z h),Measure.map_apply (mk_meas n) h,
    Measure.restrict_apply (mk_meas n (z h)),Measure.restrict_apply (mk_meas n h)]
  have d : MeasurePreserving (fun x : Fin (n+2) → E => f ∘ x)
      (finite μ (n+2)) (finite ν (n+2)) :=
    measurePreserving_pi _ _ (f := fun _ => f) (fun _ => m)
  have e := d.measure_preimage ((mk_meas n h).inter
    (good_meas c.left c.right n)).nullMeasurableSet
  exact e


theorem split_exists (P : Measure ℝ) [IsProbabilityMeasure P] [NullSingletonClass P] :
    ∃ A B : Set ℝ, Colors P A B := by
  let x := quantile P (1/2)
  have hx : (P (Iic x)).toReal = 1/2 :=
    (quantile_facts P (u := 1/2) (by constructor <;> norm_num)).1
  refine ⟨Iic x,(Iic x)ᶜ,measurableSet_Iic,measurableSet_Iic.compl,disjoint_compl_right,?_,?_⟩
  · intro h
    rw [h] at hx
    norm_num at hx
  · intro h
    have e := measure_add_measure_compl (μ := P) (s := Iic x) measurableSet_Iic
    rw [h,add_zero,measure_univ] at e
    rw [e] at hx
    norm_num at hx

end RenewalSymmetry.Marker
