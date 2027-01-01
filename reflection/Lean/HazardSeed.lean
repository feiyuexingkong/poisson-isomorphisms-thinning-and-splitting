module

public import HazardChoose

@[expose] public section

/-! # A uniform success component and a normalized tilted failure law -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

structure Seed (A B : Measure ℝ) (u v a c : ℝ) : Prop where
  start : 0 < u
  width : u < v
  tilt : 0 < a
  height : 0 < c
  success : A = ENNReal.ofReal c • volume.restrict (Ioo u v)
  common : A ≤ B
  tail : B (Ioi v) ≠ 0
  support : ∀ᵐ x ∂B, 0 < x
  normalize : ltVal (-a) B = 1
  higher : ltVal (-(a+a)) B ≠ ∞

variable {A B J : Measure ℝ} {u v a c : ℝ}

lemma Seed.nonzero (h : Seed A B u v a c) : A ≠ 0 := by
  intro e
  apply interval_mass h.width h.height
  rw [← h.success,e]
  rfl

lemma Seed.failure_ne (h : Seed A B u v a c) : B ≠ 0 := by
  intro e
  have y := h.tail
  rw [e] at y
  exact y rfl

lemma Seed.small [IsProbabilityMeasure (A+B)] (h : Seed A B u v a c) : B univ < 1 := by
  have := isFiniteMeasure_of_le (A+B) (show B ≤ A+B from Measure.le_add_left le_rfl)
  have x := ENNReal.lt_add_right (measure_ne_top B univ)
    (mt Measure.measure_univ_eq_zero.mp h.nonzero)
  rwa [add_comm,← add_apply,measure_univ (μ := A+B)] at x

theorem choose_seed [IsProbabilityMeasure J]
    (p : ∀ᵐ x ∂J, 0 < x) (cont : ContinuousPDF J) (mom : HasExpMoment J) :
    ∃ (A B : Measure ℝ) (u v a c : ℝ), A + B = J ∧ Seed A B u v a c := by
  obtain ⟨u,v,e,hu,hv,he,le,tail⟩ := interval_lower cont p
  let P := ENNReal.ofReal e • volume.restrict (Ioo u v)
  have pn : P ≠ 0 := mt Measure.measure_univ_eq_zero.mpr (interval_mass hv he)
  obtain ⟨a,r,ha,hr,sm,m,eq⟩ := select_fraction p mom le pn
  let A := ENNReal.ofReal r • P
  let B := J - A
  obtain ⟨ale,ab⟩ := fraction_le le hr sm
  have ble : B ≤ J := Measure.sub_le
  have sum : A + B = J := split ale
  have mm : ltVal (-a) J ≠ ∞ :=
    ne_top_of_le_ne_top m (tilt_le (p.mono fun _ ht => ht.le) (le_add_of_nonneg_right ha.le))
  have ma : ltVal (-a) A ≠ ∞ := ne_top_of_le_ne_top mm (lintegral_mono' ale le_rfl)
  have q : ltVal (-a) A + ltVal (-a) B = ltVal (-a) J := by
    rw [ltVal,ltVal,← lintegral_add_measure,sum]
    rfl
  have norm : ltVal (-a) B = 1 := by
    apply (ENNReal.add_right_inj ma).mp
    rw [q,eq]
    have v : ltVal (-a) A = ENNReal.ofReal r * ltVal (-a) P := by
      unfold A ltVal
      rw [lintegral_smul_measure,smul_eq_mul]
    rw [v]
  refine ⟨A,B,u,v,a,r*e,sum,hu,hv,ha,mul_pos hr he,?_,ab,?_,ae_mono ble p,norm,
    ne_top_of_le_ne_top m (lintegral_mono' ble le_rfl)⟩
  · unfold A P
    rw [smul_smul,ENNReal.ofReal_mul hr.le]
  · intro z
    have w := (ab (Ioi v)).trans_eq z
    apply tail
    rw [← sum,add_apply,nonpos_iff_eq_zero.mp w,z,add_zero]

end RenewalSymmetry.Hazard
