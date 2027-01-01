module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Countable labelled mixtures

The weights are real numbers. Components are probability measures on
one space, so the same construction also handles unequal fibres.
-/
open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
namespace EquivariantThinning
namespace Label

variable {I S : Type*} {w : I → ℝ}

structure Weights (w : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  total : HasSum w 1

def part (w : I → ℝ) (A : Set I) := ∑' i, A.indicator w i

def subsums (w : I → ℝ) := range (part w)

def energy (w : I → ℝ) := ∑' i, w i ^ 2

lemma Weights.bound (hw : Weights w) (i : I) : w i ≤ 1 :=
  le_hasSum hw.total i (fun j _ => hw.nonneg j)

lemma Weights.squares (hw : Weights w) : Summable (fun i => w i ^ 2) :=
  Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => by
    rw [sq]
    exact mul_le_of_le_one_right (hw.nonneg i) (hw.bound i)) hw.total.summable

lemma part_singleton (w : I → ℝ) (i : I) : part w {i} = w i := by
  simp [part,Set.indicator]

lemma weight_mem (w : I → ℝ) (i : I) : w i ∈ subsums w := ⟨{i},part_singleton w i⟩

lemma Weights.le_part (hw : Weights w) {A : Set I} {i : I} (hi : i ∈ A) :
    w i ≤ part w A := by
  have h := le_hasSum (hw.total.summable.indicator A).hasSum i
    (fun j _ => Set.indicator_nonneg (fun k _ => hw.nonneg k) _)
  rw [Set.indicator_of_mem hi] at h
  exact h

variable [MeasurableSpace S] {μ : I → Measure S}

def mix (w : I → ℝ) (μ : I → Measure S) : Measure S :=
  Measure.sum fun i => ENNReal.ofReal (w i) • μ i

variable [∀ i, IsProbabilityMeasure (μ i)]

lemma mix_prob_sum (hw : Weights w) (A : Set S) :
    Summable (fun i => w i * (μ i).real A) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (hw.nonneg i) measureReal_nonneg)
    (fun i => mul_le_of_le_one_right (hw.nonneg i) measureReal_le_one) hw.total.summable

lemma mix_apply (hw : Weights w) {A : Set S} (m : MeasurableSet A) :
    mix w μ A = ENNReal.ofReal (∑' i, w i * (μ i).real A) := by
  rw [mix,Measure.sum_apply _ m,
    ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hw.nonneg i) measureReal_nonneg)
      (mix_prob_sum hw A)]
  refine tsum_congr fun i => ?_
  rw [smul_apply,smul_eq_mul,ENNReal.ofReal_mul (hw.nonneg i),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma mix_real (hw : Weights w) {A : Set S} (m : MeasurableSet A) :
    (mix w μ).real A = ∑' i, w i * (μ i).real A := by
  rw [measureReal_def,mix_apply hw m,ENNReal.toReal_ofReal (tsum_nonneg fun i =>
    mul_nonneg (hw.nonneg i) measureReal_nonneg)]

theorem mix_probability (hw : Weights w) : IsProbabilityMeasure (mix w μ) where
  measure_univ := by rw [mix_apply hw MeasurableSet.univ]; simp [Measure.real,hw.total.tsum_eq]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem mix_preserving {g : S → S} (mg : Measurable g)
    (h : ∀ i, MeasurePreserving g (μ i) (μ i)) (w : I → ℝ) :
    MeasurePreserving g (mix w μ) (mix w μ) := by
  refine ⟨mg,?_⟩
  rw [mix,Measure.map_sum mg.aemeasurable]
  exact congrArg Measure.sum (funext fun i => ((h i).smul_measure (ENNReal.ofReal (w i))).map_eq)

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma mix_ae [Countable I] {P : S → Prop} (h : ∀ i, ∀ᵐ x ∂μ i, P x) (w : I → ℝ) :
    ∀ᵐ x ∂mix w μ, P x := by
  simp only [ae_iff,mix,Measure.sum_apply_of_countable,smul_apply,smul_eq_mul]
  exact tsum_eq_zero_iff.mpr fun i => by rw [ae_iff.mp (h i),mul_zero]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem mix_diffuse [Countable I] [∀ i, NullSingletonClass (μ i)]
    (w : I → ℝ) : NullSingletonClass (mix w μ) where
  measure_singleton x := by
    simp [mix,Measure.sum_apply_of_countable,smul_apply]

end Label
end EquivariantThinning
