module

public import HazardInterior
public import HazardSmooth
public import Decoration

@[expose] public section

/-!
# A continuous bounded density for the gap law of the actual segment

The internal sum may be zero for a segment of two entries. Both end gaps
are strictly positive almost surely. Their subprobabilities each have
half of the chosen truncated density.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

open Segment

lemma conv_positive {U V : Measure ℝ} [SFinite V]
    (hu : ∀ᵐ t ∂U, 0 ≤ t) (hv : ∀ᵐ t ∂V, 0 < t) :
    ∀ᵐ t ∂U ∗ V, 0 < t := by
  rw [Measure.conv,ae_map_iff (by fun_prop) measurableSet_Ioi,
    Measure.ae_prod_iff_ae_ae (p := fun x : ℝ × ℝ => 0 < x.1 + x.2)
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))]
  exact hu.mono fun _ hx => hv.mono fun _ hy => add_pos_of_nonneg_of_pos hx hy

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {L R : Set E}
  {len : E → ℝ} {F D : Measure ℝ} [IsProbabilityMeasure μ]

lemma interior_finite (a : Decoration μ L R len F D) :
    IsFiniteMeasure (interiorLaw μ L R len) := by
  have := a.probability
  have z (M : Measure ℝ) : ltVal 0 M = M univ := by simp [ltVal,test]
  have e := factor_transform (z := 0) (μ := μ) a.left a.right a.disjoint a.measurable
  rw [z,z,z,z,measure_univ,
    Measure.map_apply a.measurable MeasurableSet.univ,
    Measure.map_apply a.measurable MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,Measure.restrict_apply_univ] at e
  constructor
  apply lt_top_iff_ne_top.mpr
  intro bad
  rw [bad,ENNReal.top_mul (mul_ne_zero a.pl a.pr)] at e
  exact ENNReal.one_ne_top e

theorem segment_convolution (a : Decoration μ L R len F D) (p : ∀ᵐ x ∂F, 0 < x) :
    gaps μ L R len =
      interiorLaw μ L R len ∗ (((μ.restrict L).map len) ∗ ((μ.restrict R).map len)) := by
  have := a.probability
  have := interior_finite a
  have h : ∀ᵐ x ∂μ, 0 < len x := by
    rw [← a.total,ae_map_iff a.measurable.aemeasurable measurableSet_Ioi] at p
    exact p
  have w (s : Set E) : ∀ᵐ x ∂(μ.restrict s).map len, 0 < x := by
    rw [ae_map_iff a.measurable.aemeasurable measurableSet_Ioi]
    exact ae_restrict_of_ae h
  apply ltVal_ext (a.support p) (conv_positive (interior_nonneg a.measurable h)
    (conv_positive ((w L).mono fun _ hx => hx.le) (w R)))
  intro z _hz
  rw [ltVal_conv,ltVal_conv]
  exact factor_transform a.left a.right a.disjoint a.measurable

theorem segment_smooth (a : Decoration μ L R len F D)
    (p : ∀ᵐ x ∂F, 0 < x) (hd : BoundedPDF D) : ContinuousPDF (gaps μ L R len) := by
  have := interior_finite a
  have l : BoundedPDF ((μ.restrict L).map len) := a.toLeft.symm ▸ hd.half
  have r : BoundedPDF ((μ.restrict R).map len) := a.toRight.symm ▸ hd.half
  rw [segment_convolution a p]
  exact (l.smooth r).mix

theorem regularization (F : Measure ℝ) [IsProbabilityMeasure F]
    (ac : F ≪ volume) (p : ∀ᵐ x ∂F, 0 < x) :
    ∃ D : Measure ℝ, D ≤ F ∧ D ≠ 0 ∧ BoundedPDF D ∧
      ∀ {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
        {L R : Set E} {len : E → ℝ}, Decoration μ L R len F D →
          IsProbabilityMeasure (gaps μ L R len) ∧
          (∀ᵐ x ∂gaps μ L R len, 0 < x) ∧ ContinuousPDF (gaps μ L R len) := by
  obtain ⟨D,h,ne,b⟩ := truncate ac
  exact ⟨D,h,ne,b,fun {_} _ {_} _ {_ _ _} a =>
    ⟨a.probability,a.support p,segment_smooth a p b⟩⟩

end RenewalSymmetry.Hazard
