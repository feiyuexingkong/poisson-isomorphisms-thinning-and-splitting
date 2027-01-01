module

public import HazardInterval

@[expose] public section

/-!
# Choosing a small exponential tilt and an exact success fraction

For a positive submeasure P of J, scale P down until the exponentially
tilted failure measure has mass one. The choice leaves a copy of the
success measure in the failures and allows a second tilt of the same size.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RenewalSymmetry.Hazard

variable {J P : Measure ℝ} {a r : ℝ}

lemma tilt_strict [IsFiniteMeasure J] (p : ∀ᵐ x ∂J, 0 < x) (ne : J ≠ 0) (ha : 0 < a) :
    J univ < ltVal (-a) J := by
  calc
    J univ = ∫⁻ _t, (1 : ℝ≥0∞) ∂J := by simp
    _ < ltVal (-a) J := by
      apply lintegral_strict_mono ne (test_meas _).aemeasurable (by simp)
      filter_upwards [p] with x hx
      have h := Real.one_lt_exp_iff.mpr (mul_pos ha hx)
      simpa only [test,neg_neg,ENNReal.ofReal_one] using
        (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr h

variable [IsProbabilityMeasure J]

lemma select_fraction (p : ∀ᵐ x ∂J, 0 < x) (mom : HasExpMoment J)
    (le : P ≤ J) (ne : P ≠ 0) :
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ r+r < 1 ∧ ltVal (-(a+a)) J ≠ ∞ ∧
      ltVal (-a) J = ENNReal.ofReal r * ltVal (-a) P + 1 := by
  obtain ⟨t,ht,fin⟩ := mom
  have := isFiniteMeasure_of_le J le
  have pm : ∀ᵐ x ∂J, 0 ≤ x := p.mono fun _ hx => hx.le
  have m : 0 < (P univ).toReal :=
    ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp ne) (measure_ne_top _ _)
  have b : Tendsto (fun y => (ltVal (-y) J).toReal) (𝓝 (0:ℝ)) (𝓝 1) := by
    have s := (ENNReal.continuousAt_toReal (measure_ne_top J univ)).tendsto.comp
      (tilt_zero pm ht fin)
    simpa only [measure_univ,ENNReal.toReal_one,Function.comp_def] using s
  have e : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a ∧ a < t/2 ∧
      (ltVal (-a) J).toReal < 1 + (P univ).toReal/2 := by
    have h := b.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < t/2 by positivity)),
      h.eventually (gt_mem_nhds (show 1 < 1 + (P univ).toReal/2 by linarith))] with a ha u g
    exact ⟨ha,u,g⟩
  obtain ⟨a,ha,u,g⟩ := e.exists
  have f := ne_top_of_le_ne_top fin (tilt_le (b := a) pm (by linarith))
  have f' := ne_top_of_le_ne_top f
    (show ltVal (-a) P ≤ ltVal (-a) J from lintegral_mono' le le_rfl)
  have v : 1 < (ltVal (-a) J).toReal := by
    have t := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) f).mpr
      (tilt_strict p (IsProbabilityMeasure.ne_zero _) ha)
    simpa using t
  have w : (P univ).toReal < (ltVal (-a) P).toReal :=
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) f').mpr (tilt_strict (ae_mono le p) ne ha)
  let r := ((ltVal (-a) J).toReal - 1) / (ltVal (-a) P).toReal
  have s := m.trans w
  have hr : 0 < r := div_pos (sub_pos.mpr v) s
  have small : r < 1/2 := (div_lt_iff₀ s).mpr (by linarith)
  refine ⟨a,r,ha,hr,by linarith,
    ne_top_of_le_ne_top fin (tilt_le pm (by linarith)),?_⟩
  have q : (ltVal (-a) J).toReal = r * (ltVal (-a) P).toReal + 1 := by
    unfold r
    rw [div_mul_cancel₀ _ s.ne',sub_add_cancel]
  have q' := congrArg ENNReal.ofReal q
  rwa [ENNReal.ofReal_toReal f,ENNReal.ofReal_add (mul_pos hr s).le zero_le_one,
    ENNReal.ofReal_mul hr.le,ENNReal.ofReal_toReal f',ENNReal.ofReal_one] at q'

lemma fraction_le (le : P ≤ J) (hr : 0 < r) (small : r+r < 1) :
    let A := ENNReal.ofReal r • P
    A ≤ J ∧ A ≤ J - A := by
  intro A
  have d : A+A ≤ J := by
    unfold A
    rw [← add_smul,← ENNReal.ofReal_add hr.le hr.le]
    apply Measure.le_iff.mpr
    intro s _
    rw [smul_apply,smul_eq_mul]
    exact (mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.mpr small.le)).trans (le s)
  have h : A ≤ J := (Measure.le_add_right le_rfl).trans d
  have := isFiniteMeasure_of_le J h
  refine ⟨h,?_⟩
  apply Measure.le_of_add_le_add_left (μ := A)
  rwa [split h]

end RenewalSymmetry.Hazard
