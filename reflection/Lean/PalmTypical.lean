module

public import PalmTiles

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Line

variable {A : Type*} [MeasurableSpace A] {len : A → ℝ} {μ : Measure (Series A)}

def rootState (x : Series A) : State A := (x,0)

@[fun_prop] lemma rootState_meas : Measurable (rootState (A := A)) :=
  measurable_id.prodMk measurable_const

lemma mean_ne_zero {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {T : X → ℝ} (hT : Measurable T) (hp : ∀ᵐ x ∂ν, 0 < T x) : mean ν T ≠ 0 := by
  intro he
  obtain ⟨x,hx,hx'⟩ := (hp.and ((lintegral_eq_zero_iff hT.ennreal_ofReal).mp he)).exists
  exact (ENNReal.ofReal_pos.mpr hx).ne' hx'

variable [IsProbabilityMeasure μ]

/-- Point averaging in the stationary version recovers the original
two-sided sequence, without bias towards long intervals. -/
theorem raw_law (hl : Measurable len) (hμ : Invariant μ) (hp : ∀ᵐ x ∂μ, 0 < roof len x) :
    (system hl).raw (suspend μ (roof len)) =
      (mean μ (roof len))⁻¹ • μ.map rootState := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Points.raw_integral _ _ hf, suspend, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hf rootState_meas]
  congr 1
  let g (p : State A) := Points.gate (-p.2) (f (rootState p.1))
  have mg : Measurable g := Points.gate_meas measurable_snd.neg
    (hf.comp (rootState_meas.comp measurable_fst))
  have hg := good_ae hl hμ hp
  refine Eq.trans ?_ ((unfold_integral hl hμ hg mg).trans ?_)
  · apply lintegral_congr_ae
    have hpg : ∀ᵐ p ∂μ.prod (volume : Measure ℝ), Good len p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hg
    filter_upwards [hpg.filter_mono ae_restrict_le] with p h
    refine tsum_congr fun i => ?_
    change Points.gate (point len p i) (f (translate len (point len p i) p)) = _
    rw [translate_point h]
    simp only [g,change,neg_sub,point,rootState]
  · rw [lintegral_prod _ mg.aemeasurable]
    refine lintegral_congr fun x => ?_
    simpa only [zero_sub,g] using Points.gate_integral 0 (f (rootState x))

theorem intensity_law (hl : Measurable len) (hμ : Invariant μ)
    (hp : ∀ᵐ x ∂μ, 0 < roof len x) :
    (system hl).intensity (suspend μ (roof len)) = (mean μ (roof len))⁻¹ := by
  rw [Points.intensity,raw_law hl hμ hp,smul_apply,smul_eq_mul,
    Measure.map_apply rootState_meas MeasurableSet.univ]
  simp

theorem typical_law (hl : Measurable len) (hμ : Invariant μ) (hp : ∀ᵐ x ∂μ, 0 < roof len x)
    (ht : mean μ (roof len) ≠ ∞) :
    (system hl).typical (suspend μ (roof len)) = μ.map rootState := by
  rw [Points.typical,intensity_law hl hμ hp,raw_law hl hμ hp,inv_inv,
    smul_smul,ENNReal.mul_inv_cancel (mean_ne_zero (roof_meas hl) hp) ht,one_smul]

theorem root_mp (hl : Measurable len) (hμ : Invariant μ) (hp : ∀ᵐ x ∂μ, 0 < roof len x)
    (ht : mean μ (roof len) ≠ ∞) :
    MeasurePreserving rootState μ ((system hl).typical (suspend μ (roof len))) :=
  ⟨rootState_meas,(typical_law hl hμ hp ht).symm⟩

end Line
end RenewalSymmetry.Palm
