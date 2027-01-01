module

public import PalmReference

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Line

variable {A : Type*} [MeasurableSpace A] {len : A → ℝ}
  {F : Measure A} [IsProbabilityMeasure F] {E : Set (Series A)}

omit [IsProbabilityMeasure F] in
lemma pointed_ae {P : Series A → Prop} (hp : ∀ᵐ x ∂iid F, P x) :
    ∀ᵐ x ∂pointed F E, P x :=
  Measure.ae_smul_measure (hp.filter_mono ae_restrict_le) _

lemma pointed_mem (F : Measure A) (hE : MeasurableSet E) :
    ∀ᵐ x ∂pointed F E, x ∈ E :=
  Measure.ae_smul_measure (ae_restrict_mem hE) _

lemma pointed_probability (pE : iid F E ≠ 0) : IsProbabilityMeasure (pointed F E) := by
  constructor
  rw [pointed,normalize,smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel pE (measure_ne_top _ _)

lemma reference_intensity (hl : Measurable len) (hp : ∀ᵐ a ∂F, 0 < len a)
    (hE : MeasurableSet E) :
    (system hl).raw (renewal F len) (trigger E) = (mean F len)⁻¹ * iid F E := by
  rw [renewal,raw_law hl (iid_invariant F) (iid_roof hp),iid_mean F hl,smul_apply,smul_eq_mul,
    Measure.map_apply rootState_meas (trigger_meas hE)]
  rfl

/-- The full Palm record at a selected point is just a fresh two-sided
independent sequence conditioned on the selection event. -/
theorem reference_palm (hl : Measurable len) (hp : ∀ᵐ a ∂F, 0 < len a) (ht : mean F len ≠ ∞)
    (hE : MeasurableSet E) :
    MeasurePreserving rootState (pointed F E)
      ((system hl).selected (renewal F len) (trigger E)) := by
  obtain ⟨hi,hpalm⟩ := renewal_palm hl hp ht
  have h0 := ENNReal.inv_ne_zero.mpr ht
  have hfin := ENNReal.inv_ne_top.mpr (mean_ne_zero hl hp)
  have hs := ((system hl).change_reference (renewal F len) (E := trigger E)
    (by rwa [hi]) (by rwa [hi])).2
  refine ⟨rootState_meas,?_⟩
  rw [hs,← hpalm.map_eq,pointed,normalize,normalize,
    Measure.restrict_map rootState_meas (trigger_meas hE),
    Measure.map_smul _ rootState_meas.aemeasurable,
    Measure.map_apply rootState_meas MeasurableSet.univ,Set.preimage_univ]
  rfl

theorem mean_reach (hl : Measurable len) (hp : ∀ᵐ a ∂F, 0 < len a) (ht : mean F len ≠ ∞)
    (hE : MeasurableSet E) (pE : iid F E ≠ 0) :
    mean (pointed F E) (reach len E) = mean F len / iid F E := by
  have := renewal_probability hl hp ht
  let T (p : State A) := reach len E p.1
  have hT : Measurable T := (reach_meas hl hE).comp measurable_fst
  have hm := mean_of_mp (T := reach len E) (reference_palm hl hp ht hE) hT
    (ae_of_all _ fun _ => rfl)
  rw [hm,(system hl).mean_selected _ (renewal_stationary hl hp)
    (renewal_equivariant hl hp) (trigger_meas hE) hT (covers_renewal hl hp hE pE),
    reference_intensity hl hp hE, ENNReal.mul_inv (.inl (ENNReal.inv_ne_zero.mpr ht))
      (.inr pE), inv_inv, div_eq_mul_inv]

/-- Re-rooting the suspension at any positive-probability Borel selection
event leaves the stationary law unchanged. The map re-centers at the
interval containing the origin, which may lie beyond several old points. -/
theorem rebase_mp (hl : Measurable len) (hp : ∀ᵐ a ∂F, 0 < len a) (ht : mean F len ≠ ∞)
    (hE : MeasurableSet E) (pE : iid F E ≠ 0) :
    MeasurePreserving (center len) (suspend (pointed F E) (reach len E)) (renewal F len) := by
  have := renewal_probability hl hp ht
  let T (p : State A) := reach len E p.1
  have hT : Measurable T := (reach_meas hl hE).comp measurable_fst
  have ha := (system hl).realize_selected _ (renewal_stationary hl hp)
    (renewal_equivariant hl hp) (trigger_meas hE) hT (covers_renewal hl hp hE pE)
    (by rw [reference_intensity hl hp hE]; exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ht) pE)
    (by rw [reference_intensity hl hp hE]
        exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (mean_ne_zero hl hp)) (measure_ne_top _ _))
  have hb := suspend_map (reference_palm hl hp ht hE) (reach_meas hl hE)
    hT (ae_of_all _ fun _ => rfl)
  have eq : (system hl).realize ∘ (fun p : State A => (rootState p.1,p.2)) = center len := by
    funext p
    change center len (p.1,0 + p.2) = _
    simp
  rw [← eq]
  exact ha.comp hb

end Line
end RenewalSymmetry.Palm
