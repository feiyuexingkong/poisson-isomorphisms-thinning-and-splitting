module

public import Reweighted
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Choosing the positive bounded part of an absolutely continuous gap law

The full truncation is twice the mass assigned to each direction.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

structure PDF (J : Measure ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  law : J = volume.withDensity (fun x => ENNReal.ofReal (f x))

def BoundedPDF (J : Measure ℝ) : Prop :=
  ∃ (f : ℝ → ℝ) (C : ℝ), PDF J f ∧ 0 < C ∧ ∀ x, f x ≤ C

def ContinuousPDF (J : Measure ℝ) : Prop :=
  ∃ (f : ℝ → ℝ) (C : ℝ), PDF J f ∧ Continuous f ∧ 0 < C ∧ ∀ x, f x ≤ C

variable {J : Measure ℝ} {f : ℝ → ℝ}

lemma PDF.ac (h : PDF J f) : J ≪ volume :=
  h.law.symm ▸ withDensity_absolutelyContinuous _ _

lemma PDF.integrable [IsFiniteMeasure J] (h : PDF J f) : Integrable f := by
  apply (lintegral_ofReal_ne_top_iff_integrable h.measurable.aestronglyMeasurable
    (Eventually.of_forall h.nonneg)).mp
  have e := measure_ne_top J univ
  rw [h.law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at e
  exact e

lemma exists_pdf [IsFiniteMeasure J] (h : J ≪ volume) : ∃ f, PDF J f := by
  refine ⟨fun x => (J.rnDeriv volume x).toReal,
    (Measure.measurable_rnDeriv _ _).ennreal_toReal,fun _ => ENNReal.toReal_nonneg,?_⟩
  refine (Measure.withDensity_rnDeriv_eq J volume h).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [Measure.rnDeriv_lt_top J volume] with t ht
  exact (ENNReal.ofReal_toReal ht.ne).symm

lemma PDF.domination (h : PDF J f) {C : ℝ} (hf : ∀ x, f x ≤ C) :
    J ≤ ENNReal.ofReal C • (volume : Measure ℝ) := by
  rw [h.law,← withDensity_const]
  exact withDensity_mono (Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (hf x))

lemma PDF.restrict (h : PDF J f) {s : Set ℝ} (hs : MeasurableSet s) :
    PDF (J.restrict s) (s.indicator f) := by
  refine ⟨h.measurable.indicator hs,fun x => indicator_nonneg (fun _ _ => h.nonneg _) _,?_⟩
  have e : (fun x => ENNReal.ofReal (s.indicator f x)) =
      s.indicator (fun x => ENNReal.ofReal (f x)) := by
    funext x
    by_cases hx : x ∈ s <;> simp [indicator,hx]
  rw [h.law,e,withDensity_indicator hs,restrict_withDensity hs]

lemma PDF.smul (h : PDF J f) {a : ℝ} (ha : 0 ≤ a) :
    PDF (ENNReal.ofReal a • J) (fun t => a * f t) := by
  refine ⟨measurable_const.mul h.measurable,fun t => mul_nonneg ha (h.nonneg t),?_⟩
  rw [h.law,← withDensity_smul _ h.measurable.ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.smul_apply,smul_eq_mul,ENNReal.ofReal_mul ha]

lemma BoundedPDF.half (h : BoundedPDF J) : BoundedPDF ((2:ℝ≥0∞)⁻¹ • J) := by
  obtain ⟨f,C,p,hC,b⟩ := h
  rw [show (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal (2:ℝ)⁻¹ by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num]
  exact ⟨_,(2:ℝ)⁻¹ * C,p.smul (by positivity),by positivity,
    fun x => mul_le_mul_of_nonneg_left (b x) (by positivity)⟩

lemma nonzero_cut (J : Measure ℝ) [IsProbabilityMeasure J] (f : ℝ → ℝ) :
    ∃ L : ℝ, 0 < L ∧ J {x | f x ≤ L} ≠ 0 := by
  by_contra! fail
  have s : ⋃ n : ℕ, {x | f x ≤ (n:ℝ) + 1} = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt (f x)
    exact ⟨n,show f x ≤ (n:ℝ) + 1 by linarith⟩
  have m : J (⋃ n : ℕ, {x | f x ≤ (n:ℝ) + 1}) = 0 :=
    measure_iUnion_null (fun n => fail _ (by positivity))
  rw [s,measure_univ] at m
  exact one_ne_zero m

theorem truncate [IsProbabilityMeasure J] (h : J ≪ volume) :
    ∃ D : Measure ℝ, D ≤ J ∧ D ≠ 0 ∧ BoundedPDF D := by
  obtain ⟨f,hf⟩ := exists_pdf h
  obtain ⟨L,hL,ne⟩ := nonzero_cut J f
  let s := {x | f x ≤ L}
  have hs : MeasurableSet s := measurableSet_le hf.measurable measurable_const
  refine ⟨J.restrict s,Measure.restrict_le_self,mt Measure.restrict_eq_zero.mp ne,
    s.indicator f,L,hf.restrict hs,hL,?_⟩
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact hx
  · rw [indicator_of_notMem hx]
    exact hL.le

end RenewalSymmetry.Hazard
