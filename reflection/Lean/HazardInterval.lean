module

public import HazardSmooth
public import HazardMoment

@[expose] public section

/-! # A positive density interval with positive mass above it -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RenewalSymmetry.Hazard

variable {J P : Measure ℝ} {f g : ℝ → ℝ} {c u v : ℝ}

lemma PDF.le_of_ae (h : PDF J f) (k : PDF P g) (a : f ≤ᵐ[volume] g) : J ≤ P := by
  rw [h.law,k.law]
  exact withDensity_mono (a.mono fun _ ht => ENNReal.ofReal_le_ofReal ht)

lemma PDF.ae_of_le (h : PDF J f) (k : PDF P g) (a : J ≤ P) : f ≤ᵐ[volume] g := by
  have w : (fun t => ENNReal.ofReal (f t)) ≤ᵐ[volume] (fun t => ENNReal.ofReal (g t)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite h.measurable.ennreal_ofReal
    intro s hs _
    have e := a s
    rwa [h.law,k.law,withDensity_apply _ hs,withDensity_apply _ hs] at e
  exact w.mono fun t ht => (ENNReal.ofReal_le_ofReal_iff (k.nonneg t)).mp ht

lemma PDF.uniform {s : Set ℝ} (hs : MeasurableSet s) (hc : 0 ≤ c) :
    PDF (ENNReal.ofReal c • volume.restrict s) (s.indicator (fun _ => c)) := by
  refine ⟨measurable_const.indicator hs,indicator_nonneg (fun _ _ => hc),?_⟩
  have e : (fun x => ENNReal.ofReal (s.indicator (fun _ => c) x)) =
      s.indicator (fun _ => ENNReal.ofReal c) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx,indicator]
  rw [e,withDensity_indicator hs,withDensity_const]

lemma PDF.lower {s : Set ℝ} (h : PDF J f) (hs : MeasurableSet s) (hc : 0 ≤ c)
    (b : ∀ x ∈ s, c ≤ f x) : ENNReal.ofReal c • volume.restrict s ≤ J := by
  apply (PDF.uniform hs hc).le_of_ae h
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact b x hx
  · rw [indicator_of_notMem hx]
    exact h.nonneg x

lemma interval_mass (huv : u < v) (hc : 0 < c) :
    (ENNReal.ofReal c • volume.restrict (Ioo u v)) univ ≠ 0 := by
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Ioo]
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne'
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne'

lemma PDF.positive_point [IsProbabilityMeasure J] (h : PDF J f)
    (p : ∀ᵐ x ∂J, 0 < x) : ∃ x : ℝ, 0 < x ∧ 0 < f x := by
  by_contra! bad
  have e : J (Ioi 0) = J univ :=
    measure_congr (p.mono fun t ht => ⟨fun _ => mem_univ t,fun _ => ht⟩)
  rw [measure_univ,h.law,withDensity_apply _ measurableSet_Ioi] at e
  have v : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (f t)) = 0 := by
    apply (lintegral_eq_zero_iff h.measurable.ennreal_ofReal).mpr
    exact (ae_restrict_mem measurableSet_Ioi).mono
      fun t ht => ENNReal.ofReal_eq_zero.mpr (bad t ht)
  exact zero_ne_one (v.symm.trans e)

theorem interval_lower [IsProbabilityMeasure J] (h : ContinuousPDF J)
    (p : ∀ᵐ x ∂J, 0 < x) :
    ∃ u v c : ℝ, 0 < u ∧ u < v ∧ 0 < c ∧
      ENNReal.ofReal c • volume.restrict (Ioo u v) ≤ J ∧ J (Ioi v) ≠ 0 := by
  obtain ⟨f,_,hf,cont,_,_⟩ := h
  obtain ⟨x,hx,hv⟩ := hf.positive_point p
  obtain ⟨c,hc,b⟩ := exists_between hv
  obtain ⟨δ,hδ,d⟩ := Metric.continuous_iff.mp cont x (f x - c) (sub_pos.mpr b)
  have q (t : ℝ) (ht : x-δ < t) (hu : t < x+δ) : c ≤ f t := by
    have r := d t (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq,abs_lt] at r
    linarith
  obtain ⟨u,hu,u'⟩ := exists_between (show max 0 (x-δ) < x from
    max_lt hx (sub_lt_self _ hδ))
  refine ⟨u,x,c,(le_max_left _ _).trans_lt hu,u',hc,
    hf.lower measurableSet_Ioo hc.le (fun t ht => q t
      ((le_max_right _ _).trans_lt (hu.trans ht.1)) (by linarith [ht.2])),?_⟩
  have l : ENNReal.ofReal c • volume.restrict (Ioo x (x+δ)) ≤ J :=
    hf.lower measurableSet_Ioo hc.le (fun t ht => q t (by linarith [ht.1]) ht.2)
  have u0 := pos_iff_ne_zero.mpr (interval_mass (lt_add_of_pos_right x hδ) hc)
  have m := l (Ioi x)
  rw [smul_apply,Measure.restrict_apply measurableSet_Ioi,
    inter_eq_right.mpr Ioo_subset_Ioi_self] at m
  rw [smul_apply,Measure.restrict_apply_univ] at u0
  exact (u0.trans_le m).ne'

end RenewalSymmetry.Hazard
