module

public import ArrowIntegral
public import SegmentProduct
public import HazardFirst
public import TransformUnique

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E] {L R : Set E} {μ : Measure E}
variable {len : E → ℝ} {F D : Measure ℝ} {z : ℝ}

/-- Extra data can be stored with the gap and the letter. The two colour
submeasures and the gap marginal suffice to determine the skeleton law. -/
structure Decoration (μ : Measure E) (L R : Set E) (len : E → ℝ)
    (F D : Measure ℝ) : Prop extends Colors μ L R where
  measurable : Measurable len
  total : μ.map len = F
  toLeft : (μ.restrict L).map len = (2 : ℝ≥0∞)⁻¹ • D
  toRight : (μ.restrict R).map len = (2 : ℝ≥0∞)⁻¹ • D

variable [IsProbabilityMeasure μ]

lemma Decoration.probability (a : Decoration μ L R len F D) :
    IsProbabilityMeasure (gaps μ L R len) := by
  let := law_prob a.toColors
  constructor
  rw [gaps,Measure.map_apply (duration_meas a.measurable) MeasurableSet.univ,
    preimage_univ,measure_univ]

lemma Decoration.support (a : Decoration μ L R len F D)
    (pos : ∀ᵐ x ∂F, 0 < x) : ∀ᵐ x ∂gaps μ L R len, 0 < x := by
  rw [← a.total, ae_map_iff a.measurable.aemeasurable measurableSet_Ioi] at pos
  exact gaps_positive a.measurable pos _ _


omit [IsProbabilityMeasure μ] in
lemma mask_transform {m d : ℝ} (l : MeasurableSet L) (r : MeasurableSet R)
    (sep : Disjoint L R) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (h : (∫⁻ x, test z (len x) ∂μ) = ENNReal.ofReal (2*m+d))
    (ha : (∫⁻ x in L, test z (len x) ∂μ) = ENNReal.ofReal m)
    (hr : (∫⁻ x in R, test z (len x) ∂μ) = ENNReal.ofReal m)
    (p : Bool) : (∫⁻ x in mask L R p, test z (len x) ∂μ) =
      ENNReal.ofReal (d + if p then 0 else m) := by
  cases p
  · have e : mask L R false = Rᶜ := by ext; simp [mask]
    rw [e]
    apply (ENNReal.add_right_inj (a := ENNReal.ofReal m) ENNReal.ofReal_ne_top).mp
    conv => lhs; lhs; rw [← hr]
    rw [lintegral_add_compl _ r, h, ← ENNReal.ofReal_add hm (by simp; positivity)]
    congr 1
    simp
    ring
  · have e : mask L R true = (L ∪ R)ᶜ := by ext; simp [mask, and_comm]
    rw [e, ite_eq_left rfl, add_zero]
    apply (ENNReal.add_right_inj (a := ENNReal.ofReal (2*m)) ENNReal.ofReal_ne_top).mp
    have u : (∫⁻ x in L ∪ R, test z (len x) ∂μ) = ENNReal.ofReal (2*m) := by
      rw [lintegral_union r sep, ha, hr, ← ENNReal.ofReal_add hm hm, two_mul]
    conv => lhs; lhs; rw [← u]
    rw [lintegral_add_compl _ (l.union r), h, ENNReal.ofReal_add (by positivity) hd]


lemma Decoration.transform [IsProbabilityMeasure F] (a : Decoration μ L R len F D)
    (pos : ∀ᵐ x ∂F, 0 < x) (dom : D ≤ F) (hz : 0 < z) :
    ltVal z (gaps μ L R len) = ENNReal.ofReal (evaluated z F D) := by
  let f := (ltVal z F).toReal
  let c := (ltVal z D).toReal
  have hf : ltVal z F ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top _ _)
    (Hazard.ltVal_le_mass pos hz)
  have eq : ltVal z D ≤ ltVal z F := lintegral_mono' dom le_rfl
  have hd : ltVal z D ≠ ∞ := ne_top_of_le_ne_top hf eq
  have hc : c ≤ f := ENNReal.toReal_mono hf eq
  have half (S : Set E) (hS : (μ.restrict S).map len = (2 : ℝ≥0∞)⁻¹ • D) :
      (∫⁻ x in S, test z (len x) ∂μ) = ENNReal.ofReal (c/2) := by
    rw [← lintegral_map (test_meas z) a.measurable, hS, lintegral_smul_measure,
      smul_eq_mul, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), div_eq_mul_inv,
      ENNReal.ofReal_toReal hd, mul_comm]
    norm_num [ltVal]
  have h1 := half _ a.toLeft
  have h2 := half _ a.toRight
  have h0 : 0 ≤ c/2 := div_nonneg ENNReal.toReal_nonneg (by norm_num)
  have h3 := sub_nonneg.mpr hc
  have e : 2*(c/2)+(f-c) = f := by ring
  have ht : 2*(c/2)+(f-c) < 1 := by rw [e]; exact Hazard.real_lt pos hz
  have total : (∫⁻ x, test z (len x) ∂μ) = ENNReal.ofReal (2*(c/2)+(f-c)) := by
    rw [← lintegral_map (test_meas z) a.measurable, a.total, e, ENNReal.ofReal_toReal hf]
    rfl
  exact gaps_transform a.left a.right a.disjoint a.measurable h0 h3 ht h1 h2
    (mask_transform a.left a.right a.disjoint h0 h3 total h1 h2)

omit [IsProbabilityMeasure μ] in
lemma real_transform_pos {A : Measure ℝ} [IsFiniteMeasure A] (pos : ∀ᵐ x ∂A, 0 < x)
    (ne : A ≠ 0) (hz : 0 < z) : 0 < (ltVal z A).toReal := by
  apply ENNReal.toReal_pos _ (ne_top_of_le_ne_top (measure_ne_top _ _)
    (Hazard.ltVal_le_mass pos hz))
  apply ne_of_gt
  rw [ltVal, lintegral_pos_iff_support (test_meas z)]
  have s : Function.support (test z) = univ :=
    Set.eq_univ_of_forall fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [s]
  exact pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp ne)

variable {E' : Type*} [MeasurableSpace E'] {L' R' : Set E'} {μ' : Measure E'}
variable {len' : E' → ℝ} [IsProbabilityMeasure μ']

/-- The two actual distributions of the total duration of a complete record
agree. Both are computed by summing restricted products of the input laws. -/
theorem same_gap_law {A B : Measure ℝ} [IsProbabilityMeasure (A+B)]
    (pos : ∀ᵐ x ∂(A+B), 0 < x) (ne : A ≠ 0)
    (a : Decoration μ L R len (A+B) A)
    (b : Decoration μ' L' R' len' (firstLaw A B) (halfLaw A B)) :
    gaps μ L R len = gaps μ' L' R' len' := by
  have aa : A ≤ A+B := Measure.le_add_right le_rfl
  have bb : B ≤ A+B := Measure.le_add_left le_rfl
  have := isFiniteMeasure_of_le _ aa
  have := isFiniteMeasure_of_le _ bb
  have pa := ae_mono aa pos
  have pb := ae_mono bb pos
  have pu := Hazard.positive_first pa pb
  have := a.probability
  have := b.probability
  have mass : (A univ).toReal + (B univ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← add_apply,measure_univ,ENNReal.toReal_one]
  have := RenewalSymmetry.probability
    (ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp ne) (measure_ne_top _ _))
    ENNReal.toReal_nonneg mass (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  apply ltVal_ext (a.support pos) (b.support pu)
  intro z hz
  have fa := ne_top_of_le_ne_top (measure_ne_top _ _) (Hazard.ltVal_le_mass pa hz)
  have fb := ne_top_of_le_ne_top (measure_ne_top _ _) (Hazard.ltVal_le_mass pb hz)
  have sm : (ltVal z A).toReal + (ltVal z B).toReal < 1 := by
    rw [← ENNReal.toReal_add fa fb,ltVal,ltVal,← lintegral_add_measure]
    exact Hazard.real_lt pos hz
  have tr := measure_bridge (real_transform_pos pa ne hz) ENNReal.toReal_nonneg sm
    (ENNReal.ofReal_toReal fa).symm (ENNReal.ofReal_toReal fb).symm
  rw [a.transform pos aa hz,b.transform pu tr.1.2 hz,tr.2]

end RenewalSymmetry.Segment
