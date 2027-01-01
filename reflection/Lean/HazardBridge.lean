module

public import HazardLower

@[expose] public section

/-! # Comparing the first-success law with the lower envelope -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

variable {A B : Measure ℝ} {u v a c w L ε : ℝ}

lemma lower_early (ha : 0 < a) (hw : 0 ≤ w) (hε : 0 < ε)
    (b : ENNReal.ofReal ε • volume.restrict (Icc w L) ≤ firstLaw A B) :
    (ENNReal.ofReal (ε/2) • lowerLaw a w).restrict (Iic L) ≤
      (firstLaw A B).restrict (Iic L) := by
  refine le_trans ?_ (Measure.restrict_mono subset_rfl b)
  apply ((lower_pdf ha hw).smul (show 0 ≤ ε/2 by positivity)).restrict_le
    (PDF.uniform measurableSet_Icc hε.le) measurableSet_Iic
  intro t ht
  by_cases e : w ≤ t
  · rw [indicator_of_mem (show t ∈ Icc w L from ⟨e,ht⟩)]
    have m := add_le_add (profile_le ha hw t) (profile_le (add_pos ha ha) hw t)
    linarith only [mul_le_mul_of_nonneg_left m hε.le]
  · have n : t ∉ Icc w L := fun h => e h.1
    simp [profile,e,n]

lemma Seed.lower_late [IsFiniteMeasure B] (h : Seed A B u v a c) (hw : 0 ≤ w) (hε : 0 < ε)
    (gain : ∀ x : ℝ, L < x →
      1 + Real.exp (a*w) * (tiltLaw B (a+a)).real (Ioi x) ≤ (tiltLaw B (a+a)).real (Iic x))
    (hl : 0 < L) :
    (ENNReal.ofReal ε • lowerLaw a w).restrict (Iic (w+L))ᶜ ≤
      (B ∗ (ENNReal.ofReal ε • lowerLaw a w)).restrict (Iic (w+L))ᶜ := by
  have := lower_finite h.tilt w
  rw [Measure.conv_smul_right]
  apply ((lower_pdf h.tilt hw).smul hε.le).restrict_le ((h.lower_convolution hw).smul hε.le)
    measurableSet_Iic.compl
  intro t ht
  have x : w+L < t := lt_of_not_ge (mt mem_Iic.mpr ht)
  exact mul_le_mul_of_nonneg_left
    (h.lower_pointwise t (by linarith) (gain (t-w) (by linarith))) hε.le

theorem Seed.lower [IsProbabilityMeasure (A+B)] (h : Seed A B u v a c) :
    ∃ w k : ℝ, 0 < w ∧ 0 < k ∧ ENNReal.ofReal k • envelope a w ≤ firstLaw A B := by
  have := isFiniteMeasure_of_le (A+B) (show A ≤ A+B from Measure.le_add_right le_rfl)
  have := isFiniteMeasure_of_le (A+B) (show B ≤ A+B from Measure.le_add_left le_rfl)
  have := first_probability (B := B) h.nonzero
  obtain ⟨w,hw,compact⟩ := compact_lower h.start h.width h.height h.success.ge (h.success.ge.trans h.common)
  obtain ⟨L,hl,gain⟩ := h.eventual_surplus w
  obtain ⟨ε,he,seed⟩ := compact (w+L) (lt_add_of_pos_right w hl)
  have k : 0 < ε/2 := by positivity
  have := lower_finite h.tilt w
  have := finite_smul_ofReal (lowerLaw a w) (ε/2)
  have sub : B ∗ firstLaw A B ≤ firstLaw A B :=
    le_trans (Measure.le_add_left le_rfl) (first_equation A B).ge
  have b := lower_comparison h.small sub measurableSet_Iic
    (lower_early h.tilt hw.le he seed) (h.lower_late hw.le k gain hl)
  rw [lowerLaw,smul_add] at b
  exact ⟨w,ε/2,hw,k,(Measure.le_add_right le_rfl).trans b⟩

end RenewalSymmetry.Hazard
