module

public import HalfSeries
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section
open MeasureTheory
open scoped ENNReal

noncomputable section
namespace RenewalSymmetry

variable {E : Type*} [MeasurableSpace E]

/-- Reweight each failure count by the associated half-series coefficient. -/
def reweight (T : ℕ → Measure E) : Measure E :=
  Measure.sum fun n => ENNReal.ofReal (coeff n) • T n

lemma submeasure_bound (T : ℕ → Measure E) :
    T 0 ≤ reweight T ∧ reweight T ≤ Measure.sum T := by
  constructor
  · simpa [reweight] using Measure.le_sum (fun n => ENNReal.ofReal (coeff n) • T n) 0
  · apply Measure.le_iff.mpr
    intro s hs
    rw [reweight, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    apply tsum_le_tsum
    intro n
    change ENNReal.ofReal (coeff n) * T n s ≤ T n s
    exact mul_le_of_le_one_left (by simp) (ENNReal.ofReal_le_one.mpr (coeff_le n))

variable {a b : ℝ}

theorem reweight_transform (T : ℕ → Measure E) (f : E → ℝ≥0∞)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b < 1)
    (leg : ∀ n, (∫⁻ x, f x ∂T n) = ENNReal.ofReal (a * b^n)) :
    (∫⁻ x, f x ∂(Measure.sum T)) = ENNReal.ofReal (firstHit a b) ∧
    (∫⁻ x, f x ∂reweight T) = ENNReal.ofReal (halfSeries a b) := by
  constructor
  · rw [lintegral_sum_measure, ← firstHit_series a hb h,
      ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
        ((summable_geometric_of_lt_one hb h).mul_left a)]
    exact tsum_congr leg

  · have hs : Summable fun n : ℕ => coeff n * (a * b^n) := by
      apply Summable.of_nonneg_of_le (f := fun n => a * b^n)
      · intro n
        exact mul_nonneg (coeff_pos n).le (by positivity)
      · intro n
        exact mul_le_of_le_one_left (by positivity) (coeff_le n)
      · exact (summable_geometric_of_lt_one hb h).mul_left a
    rw [reweight,lintegral_sum_measure,halfSeries,
      ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (coeff_pos i).le (by positivity)) hs]
    apply tsum_congr
    intro i
    rw [lintegral_smul_measure,smul_eq_mul,leg,ENNReal.ofReal_mul (coeff_pos i).le]

def terms (A B : Measure ℝ) : ℕ → Measure ℝ
  | 0 => A
  | n+1 => terms A B n ∗ B

def firstLaw (A B : Measure ℝ) := Measure.sum (terms A B)
def halfLaw (A B : Measure ℝ) := reweight (terms A B)

lemma law_bounds (A B : Measure ℝ) : A ≤ halfLaw A B ∧ halfLaw A B ≤ firstLaw A B :=
  submeasure_bound (terms A B)

def test (z x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-z * x))
def ltVal (z : ℝ) (P : Measure ℝ) := ∫⁻ x, test z x ∂P

lemma test_meas (z : ℝ) : Measurable (test z) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal

lemma test_add (z x y : ℝ) : test z (x+y) = test z x * test z y := by
  rw [test,test,test,mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma ltVal_conv (z : ℝ) (A B : Measure ℝ) [SFinite B] :
    ltVal z (A ∗ B) = ltVal z A * ltVal z B := by
  rw [ltVal,ltVal,ltVal,Measure.lintegral_conv (test_meas z)]
  simp_rw [test_add,lintegral_const_mul _ (test_meas z)]
  exact lintegral_mul_const _ (test_meas z)

theorem term_values {z : ℝ} {A B : Measure ℝ} [SFinite B]
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (pa : ltVal z A = ENNReal.ofReal a) (pb : ltVal z B = ENNReal.ofReal b) :
    ∀ n, ltVal z (terms A B n) = ENNReal.ofReal (a * b^n) := by
  intro n
  induction n with
  | zero => simpa only [terms,pow_zero,mul_one] using pa
  | succ n ih =>
    rw [terms,ltVal_conv,ih,pb,pow_succ,← mul_assoc,ENNReal.ofReal_mul (by positivity : 0 ≤ a * b ^ n)]

/-- Transform of each measure produced by the two mixtures. This step
requires no assumptions on the shapes of the success and failure laws. -/
theorem law_values {z : ℝ} {A B : Measure ℝ} [SFinite B]
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b < 1)
    (pa : ltVal z A = ENNReal.ofReal a) (pb : ltVal z B = ENNReal.ofReal b) :
    ltVal z (firstLaw A B) = ENNReal.ofReal (firstHit a b) ∧
    ltVal z (halfLaw A B) = ENNReal.ofReal (halfSeries a b) :=
  reweight_transform (terms A B) (test z) ha hb h (term_values ha hb pa pb)

def arrowRatio (z : ℝ) (F D : Measure ℝ) :=
  renewalRatio (ltVal z F).toReal ((ltVal z D).toReal / 2)

theorem equal_ratios {z : ℝ} {A B : Measure ℝ} [SFinite B]
    (ha : 0 < a) (hb : 0 ≤ b) (h : a+b < 1)
    (pa : ltVal z A = ENNReal.ofReal a) (pb : ltVal z B = ENNReal.ofReal b) :
    arrowRatio z (A+B) A = arrowRatio z (firstLaw A B) (halfLaw A B) := by
  have r : b < 1 := by linarith
  obtain ⟨u,c⟩ := law_values ha.le hb r pa pb
  have s : ltVal z (A+B) = ENNReal.ofReal (a+b) := by
    unfold ltVal at *
    rw [lintegral_add_measure, pa, pb, ENNReal.ofReal_add ha.le hb]
  have up : 0 < firstHit a b := div_pos ha (sub_pos.mpr r)
  have cp : 0 < halfSeries a b := (halfSeries_bounds ha hb r).1
  rw [arrowRatio,arrowRatio,s,pa,u,c,ENNReal.toReal_ofReal (add_nonneg ha.le hb),
    ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal up.le, ENNReal.toReal_ofReal cp.le]
  exact (transfer ha hb h).2.2.2

/-- The raw geometric mixture is a probability law at z=0. -/
theorem probability {A B : Measure ℝ} [SFinite B]
    (ha : 0 < a) (hb : 0 ≤ b) (h : a+b = 1)
    (pa : A Set.univ = ENNReal.ofReal a) (pb : B Set.univ = ENNReal.ofReal b) :
    IsProbabilityMeasure (firstLaw A B) := by
  have t (μ : Measure ℝ) : ltVal 0 μ = μ Set.univ := by
    simp [ltVal, test]
  have u := (law_values ha.le hb (by linarith : b < 1)
    ((t A).trans pa) ((t B).trans pb)).1
  rw [t,firstHit,show 1-b=a by linarith,div_self ha.ne', ENNReal.ofReal_one] at u
  exact ⟨u⟩

end RenewalSymmetry
