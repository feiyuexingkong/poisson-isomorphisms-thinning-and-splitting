module

public import MovingWindow
public import Moments
public import PointQuantifiers

@[expose] public section

/-!
# The Campbell measure in a bounded window

It counts the actual points of a configuration. We keep both the
point and its original configuration as coordinates.
-/
open MeasureTheory Set Function ProbabilityTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson

theorem Moments.lintegral_first (r : ℝ≥0) :
    (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure r) = r := by
  have h := first r
  have hnn (n : ℕ) : 0 ≤ weight r n := by unfold weight; positivity
  have ht := ENNReal.ofReal_tsum_of_nonneg
    (fun n : ℕ => mul_nonneg (hnn n) (Nat.cast_nonneg n : (0:ℝ) ≤ n)) h.summable
  rw [h.tsum_eq,ENNReal.ofReal_coe_nnreal] at ht
  rw [ht,poissonMeasure,lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,ENNReal.ofReal_mul (hnn n),
    ENNReal.ofReal_natCast]
  rfl

open Config
variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {η : Measure E} {r : ℝ≥0} {μ : Measure (Config E)} {A B C : Set E}

theorem Poisson.mean (P : Poisson η r μ) (ha : MeasurableSet A) (ba : IsBounded A) :
    (∫⁻ x, (count A x : ℝ≥0∞) ∂μ) = r * η A := by
  rw [← lintegral_map (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))) (P.mcount _ ha ba),
    P.laws _ ha ba,Moments.lintegral_first,ENNReal.coe_mul,ENNReal.coe_toNNReal (P.finite _ ba)]

namespace Config

def pairs (A : Set E) (x : Config E) : Measure (Config E × E) :=
  (Measure.count.restrict (x.pts ∩ A)).map (Prod.mk x)

def campbell (μ : Measure (Config E)) (A : Set E) := μ.bind (pairs A)

variable [StandardBorelSpace E]

theorem pairs_apply (ba : IsBounded A) (x : Config E) {S : Set (Config E × E)}
    (ms : MeasurableSet S) :
    pairs A x S = count (A ∩ Prod.mk x ⁻¹' S) x := by
  rw [pairs,Measure.map_apply measurable_prodMk_left ms,
    Measure.restrict_apply (measurable_prodMk_left ms),inter_comm,inter_assoc]
  have h := x.locallyFinite (A ∩ Prod.mk x ⁻¹' S) (ba.subset inter_subset_left)
  rw [Measure.count_apply_finite _ h,count,Set.ncard_eq_toFinset_card _ h]

variable [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]

theorem measurable_pairs (ma : MeasurableSet A) (ba : IsBounded A) :
    Measurable (pairs A) := by
  apply Measure.measurable_of_measurable_coe
  intro S ms
  simp only [pairs_apply ba _ ms]
  apply (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
  exact variable_count (A := fun x => A ∩ Prod.mk x ⁻¹' S)
    measurable_id ((ma.preimage measurable_snd).inter ms)
    (fun _ => ba.subset inter_subset_left)

theorem campbell_apply (ma : MeasurableSet A) (ba : IsBounded A)
    {S : Set (Config E × E)} (ms : MeasurableSet S) :
    campbell μ A S = ∫⁻ x, (count (A ∩ Prod.mk x ⁻¹' S) x : ℝ≥0∞) ∂μ := by
  rw [campbell,Measure.bind_apply ms (measurable_pairs ma ba).aemeasurable]
  simp only [pairs_apply ba _ ms]

theorem campbell_rect (ma : MeasurableSet A) (ba : IsBounded A)
    {S : Set (Config E)} (ms : MeasurableSet S) (mc : MeasurableSet C) :
    campbell μ A (S ×ˢ C) = ∫⁻ x in S, (count (A ∩ C) x : ℝ≥0∞) ∂μ := by
  rw [campbell_apply ma ba (ms.prod mc),← lintegral_indicator ms]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ S
  · have he : Prod.mk x ⁻¹' (S ×ˢ C) = C := by ext; simp [hx]
    rw [he,indicator_of_mem hx]
  · have he : Prod.mk x ⁻¹' (S ×ˢ C) = ∅ := by ext; simp [hx]
    rw [he,indicator_of_notMem hx]
    simp [count]

end Config

end UniversalPoisson
