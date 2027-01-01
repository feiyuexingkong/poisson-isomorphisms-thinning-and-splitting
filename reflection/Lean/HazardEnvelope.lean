module

public import HazardTilt
public import HazardExponential
public import HazardCompare

@[expose] public section

/-! # Exponential envelopes and their convolutions with the failure law -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

variable {J P B : Measure ℝ} {f g : ℝ → ℝ} {a w x : ℝ}

lemma PDF.add (h : PDF J f) (k : PDF P g) :
    PDF (J+P) (fun t => f t + g t) := by
  refine ⟨h.measurable.add k.measurable,fun t => add_nonneg (h.nonneg t) (k.nonneg t),?_⟩
  rw [h.law,k.law,← withDensity_add_left h.measurable.ennreal_ofReal]
  congr 1
  funext t
  rw [Pi.add_apply,ENNReal.ofReal_add (h.nonneg t) (k.nonneg t)]

lemma PDF.le (h : PDF J f) (k : PDF P g) (b : ∀ t, f t ≤ g t) : J ≤ P :=
  h.le_of_ae k (Eventually.of_forall b)

lemma PDF.restrict_le {s : Set ℝ} (h : PDF J f) (k : PDF P g)
    (m : MeasurableSet s) (b : ∀ t ∈ s, f t ≤ g t) : J.restrict s ≤ P.restrict s := by
  apply (h.restrict m).le (k.restrict m)
  intro t
  by_cases ht : t ∈ s
  · simpa [ht] using b t ht
  · simp [ht]

lemma exponential_pdf (ha : 0 < a) : PDF (exponential a) (exponentialDensity a) := by
  refine ⟨(exponential_bounds ha zero_lt_one).measurable,fun x => ?_,rfl⟩
  unfold exponentialDensity
  split <;> positivity

def profile (a w x : ℝ) : ℝ := if w ≤ x then Real.exp (-a*x) else 0

def envelope (a w : ℝ) : Measure ℝ := (ENNReal.ofReal a⁻¹ • exponential a).restrict (Ici w)

lemma finite_smul_ofReal (J : Measure ℝ) [IsFiniteMeasure J] (b : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal b • J) := by
  refine ⟨?_⟩
  rw [smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

lemma envelope_finite (ha : 0 < a) (w : ℝ) : IsFiniteMeasure (envelope a w) := by
  have := exponential_probability ha
  have := finite_smul_ofReal (exponential a) a⁻¹
  unfold envelope
  infer_instance

lemma envelope_pdf (ha : 0 < a) (hw : 0 ≤ w) :
    PDF (envelope a w) (profile a w) := by
  have e : profile a w = (Ici w).indicator (fun t => a⁻¹ * exponentialDensity a t) := by
    funext t
    by_cases ht : w ≤ t
    · simp [profile,indicator,exponentialDensity,ht,hw.trans ht,← mul_assoc,inv_mul_cancel₀ ha.ne']
    · simp [profile,indicator,ht]
  rw [e]
  exact ((exponential_pdf ha).smul (inv_pos.mpr ha).le).restrict measurableSet_Ici

lemma profile_le (ha : 0 < a) (hw : 0 ≤ w) (x : ℝ) : profile a w x ≤ 1 := by
  unfold profile
  split
  · rename_i hx
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (hw.trans hx))
  · exact zero_le_one

lemma survival_smul (J : Measure ℝ) (ha : 0 ≤ a) (x : ℝ) :
    survival (ENNReal.ofReal a • J) x = a * survival J x := by
  rw [survival,Measure.real,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha]
  rfl

lemma envelope_survival (ha : 0 < a) (hw : 0 ≤ w) (hx : w ≤ x) :
    survival (envelope a w) x = a⁻¹ * Real.exp (-a*x) := by
  have s : Ioi x ⊆ Ici w := fun _ ht => hx.trans (mem_Ioi.mp ht).le
  rw [survival,envelope,measureReal_restrict_apply measurableSet_Ioi,inter_eq_left.mpr s,
    ← survival,survival_smul _ (inv_pos.mpr ha).le,exponential_survival ha (hw.trans hx)]

end RenewalSymmetry.Hazard
