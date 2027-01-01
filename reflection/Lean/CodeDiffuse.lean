module

public import CodeMarked

@[expose] public section

/-! # No ties for the actual interval and boundary laws -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


variable {μ : Measure E} [IsProbabilityMeasure μ] {len : E → ℝ}

lemma prefix_diffuse (ms : Measurable len) (h : NullSingletonClass (μ.map len))
    (n : ℕ) (t : ℝ) :
    ∀ᵐ x ∂finite μ (n+1), (∑ i, len (x i)) ≠ t := by
  let tail := fun x : Fin n → E => ∑ i, len (x i)
  have mt : Measurable tail := by unfold tail;fun_prop
  have q : ∀ᵐ x ∂(finite μ n).prod μ, len x.2 + tail x.1 ≠ t := by
    have m : Measurable (fun x : (Fin n → E) × E => len x.2 + tail x.1) :=
      (ms.comp measurable_snd).add (mt.comp measurable_fst)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun m measurable_const).compl).mpr
    apply Eventually.of_forall
    intro x
    have e : μ (len ⁻¹' {t-tail x}) = 0 := by
      rw [← Measure.map_apply ms (measurableSet_singleton _),measure_singleton]
    change ∀ᵐ a ∂μ, len a + tail x ≠ t
    rw [ae_iff]
    simp only [ne_eq,not_not,← eq_sub_iff_add_eq]
    exact e
  have d := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => E) (fun _ => μ) 0
  have f : MeasurePreserving (fun x : Fin (n+1) → E => ((fun i : Fin n => x i.succ),x 0))
      (finite μ (n+1)) ((finite μ n).prod μ) :=
    Measure.measurePreserving_swap.comp d
  filter_upwards [f.quasiMeasurePreserving.ae q] with x hx
  rw [Fin.sum_univ_succ]
  exact hx

theorem gaps_diffuse (ms : Measurable len) (h : NullSingletonClass (μ.map len))
    (L R : Set E) : NullSingletonClass (gaps μ L R len) := by
  constructor
  intro t
  suffices p : ∀ᵐ v ∂gaps μ L R len, v ≠ t by
    rw [ae_iff] at p
    simp only [ne_eq,not_not] at p
    exact p
  rw [gaps]
  apply (ae_map_iff (duration_meas ms).aemeasurable (measurableSet_singleton t).compl).mpr
  apply Measure.ae_sum_iff.mpr
  intro n
  apply (ae_map_iff (mk_meas n).aemeasurable
    ((duration_meas ms) (measurableSet_singleton t).compl)).mpr
  exact ae_restrict_of_ae (prefix_diffuse ms h (n+1) t)

end RenewalSymmetry.Segment

namespace RenewalSymmetry.Arrows
open Segment

variable {F D : Measure ℝ} [IsProbabilityMeasure F]

theorem boundary_diffuse [NullSingletonClass F] (h : D ≤ F) :
    NullSingletonClass (gapLaw F D) := by
  let := draw_prob h
  exact gaps_diffuse (μ := draw F D) measurable_fst (by rw [marginal h];infer_instance)
    left right

lemma boundary_positive (h : D ≤ F) (ne : D ≠ 0) (hp : ∀ᵐ t ∂F, 0 < t) :
    ∀ᵐ t ∂gapLaw F D, 0 < t := by
  let := draw_prob h
  exact (decorated h ne).support hp

end RenewalSymmetry.Arrows
