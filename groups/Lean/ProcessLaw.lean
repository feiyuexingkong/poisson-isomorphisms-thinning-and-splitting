module

public import IIDCloud
public import ExpTerms

@[expose] public section

/-!
# Poisson laws on finite simple configurations

The n-th summand is the unordered law of n iid samples. As in IIDCloud,
the treatment of collisions is immaterial for a diffuse position law.
-/
open MeasureTheory Set Real IIDCloud
noncomputable section
namespace FinitePoissonSplitting

variable {S : Type*} [MeasurableSpace S] {a : ℝ}

def process (ν : Measure S) (a : ℝ) : Measure (Cloud S) :=
  Measure.sum fun n => ENNReal.ofReal (exp (-a) * expTerm a n) • (iid ν n).map sample

theorem process_weights (a : ℝ) :
    HasSum (fun n => exp (-a) * expTerm a n) 1 := by
  have h := (expTerm_hasSum a).mul_left (exp (-a))
  rwa [← exp_add, neg_add_cancel, exp_zero] at h

variable (ν : Measure S) [IsProbabilityMeasure ν] [MeasurableEq S]

theorem process_probability (ha : 0 ≤ a) : IsProbabilityMeasure (process ν a) where
  measure_univ := by
    rw [process, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.map_apply measurable_sample MeasurableSet.univ,
      preimage_univ, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (exp_pos (-a)).le (expTerm_nonneg ha n))
      (process_weights a).summable, (process_weights a).tsum_eq, ENNReal.ofReal_one]

theorem process_sum_real (ha : 0 ≤ a) {D : Set (Cloud S)} (hD : MeasurableSet D) :
    HasSum (fun n => exp (-a) * expTerm a n * (iid ν n).real (sample ⁻¹' D))
      ((process ν a).real D) := by
  let f (n : ℕ) := exp (-a) * expTerm a n * (iid ν n).real (sample ⁻¹' D)
  have pos (n : ℕ) := mul_nonneg (exp_pos (-a)).le (expTerm_nonneg ha n)
  have hn (n : ℕ) : 0 ≤ f n := mul_nonneg (pos n) measureReal_nonneg
  have hs : Summable f := Summable.of_nonneg_of_le hn
    (fun n => mul_le_of_le_one_right (pos n) measureReal_le_one) (process_weights a).summable
  have e : process ν a D = ENNReal.ofReal (∑' n, f n) := by
    rw [process, Measure.sum_apply _ hD, ENNReal.ofReal_tsum_of_nonneg hn hs]
    apply tsum_congr
    intro n
    unfold f
    rw [smul_apply, smul_eq_mul, Measure.map_apply measurable_sample hD,
      ENNReal.ofReal_mul (pos n), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [measureReal_def, e, ENNReal.toReal_ofReal (tsum_nonneg hn)]
  exact hs.hasSum

theorem process_sum (ha : 0 ≤ a) {D : Set (Cloud S)} (hD : MeasurableSet D) :
    HasSum (fun n => exp (-a) * expTerm a n *
      ∫ x, D.indicator (fun _ => (1:ℝ)) (sample x) ∂iid ν n) ((process ν a).real D) := by
  refine (process_sum_real ν ha hD).congr_fun fun n => ?_
  have w : (fun x : Fin n → S => D.indicator (fun _ => (1:ℝ)) (sample x)) =
      (sample ⁻¹' D).indicator (fun _ => (1:ℝ)) := by
    ext x
    by_cases h : sample x ∈ D <;> simp [h]
  rw [w]
  exact congrArg (fun z : ℝ => exp (-a) * expTerm a n * z)
    (integral_indicator_one (μ := iid ν n) (hD.preimage measurable_sample))

end FinitePoissonSplitting
