module

public import CodeRegular

@[expose] public section

/-! # Measurable full-measure sets for the two-sided code -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


open RenewalSymmetry.Palm.Line UniversalPoisson.Codes
namespace Compression

variable {μ : Measure E} {s : E → ℝ} {φ : E → E} (c : Compression μ s)

lemma regular_meas [MeasurableEq E] (ms : Measurable s) (mf : Measurable φ) :
    MeasurableSet {x | c.Regular φ x} := by
  have mt : MeasurableSet {x | Untied s x} := by
    unfold Untied
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_eq_fun
      (ms.comp (measurable_pi_apply _)) (ms.comp (measurable_pi_apply _))).compl
  change MeasurableSet ({x | Untied s x} ∩
    {x : Series E | ∀ i, c.read (c.pack (x i)) = x i ∧
      c.read (c.pack (φ (x i))) = φ (x i)})
  refine mt.inter ?_
  rw [Set.ofPred_forall]
  have p := c.recover.measurable.comp c.pack_meas
  exact MeasurableSet.iInter fun i => (measurableSet_eq_fun
    (p.comp (measurable_pi_apply i)) (measurable_pi_apply i)).inter
    (measurableSet_eq_fun (p.comp (mf.comp (measurable_pi_apply i)))
      (mf.comp (measurable_pi_apply i)))

lemma complete_meas [MeasurableEq E] (ms : Measurable s) (mf : Measurable φ) :
    MeasurableSet {x | c.Complete φ x} := by
  have m := c.unzip_meas ms mf
  exact (m (c.regular_meas ms mf)).inter (measurableSet_eq_fun
    ((c.zip_meas ms mf).comp m) measurable_id)

variable [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]

lemma regular_ae (ms : Measurable s) (mf : MeasurePreserving φ μ μ)
    (hn : NullSingletonClass (μ.map s)) :
    ∀ᵐ x ∂iid ℤ μ, c.Regular φ x := by
  apply (untied_ae ms hn).and
  rw [ae_all_iff]
  intro i
  have p := measurePreserving_eval_infinitePi (fun _ : ℤ => μ) i
  exact (p.quasiMeasurePreserving.ae c.original).and
    ((mf.comp p).quasiMeasurePreserving.ae c.original)

lemma complete_ae [MeasurableEq E] (ms : Measurable s) (mf : MeasurePreserving φ μ μ)
    (h : ∀ a, s (φ a) = s a) (inv : Involutive φ) (e : μ.map s = ν)
    (hn : NullSingletonClass ν) :
    ∀ᵐ x ∂iid ℤ (ν.prod unitLaw), c.Complete φ x := by
  have z := c.zip_iid ms mf h e
  rw [← z.map_eq,ae_map_iff z.measurable.aemeasurable (c.complete_meas ms mf.measurable)]
  exact (c.regular_ae ms mf (by rwa [e])).mono fun _ r => r.complete h inv

end Compression

end RenewalSymmetry.Segment
