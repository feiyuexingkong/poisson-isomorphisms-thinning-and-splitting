module

public import CodeProduct

@[expose] public section

/-! # The joint stationary law of the entire boundary and all full segment records -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


open RenewalSymmetry.Palm RenewalSymmetry.Palm.Line ProbabilityTheory UniversalPoisson.Codes

def observed (s : E → ℝ) (p : State E) : State ℝ := (s ∘ p.1,p.2)

namespace Compression

variable {μ : Measure E} [IsProbabilityMeasure μ] {s : E → ℝ} {φ : E → E}
    (c : Compression μ s)

lemma recover_totals (ms : Measurable s) (h : ∀ x, s (φ x) = s x) :
    ∀ᵐ x ∂Arrows.markedRenewal (μ.map s), ∀ i, s (c.unzip φ x.1 i) = (x.1 i).1 := by
  let : IsProbabilityMeasure (μ.map s) := by
    constructor
    rw [Measure.map_apply ms .univ,preimage_univ,measure_univ]
  apply suspend_ae _ (roof_meas measurable_fst)
  have q : ∀ᵐ x ∂Palm.Line.iid ((μ.map s).prod unitLaw), ∀ i,
      s (c.read (x i)) = (x i).1 := by
    rw [ae_all_iff]
    intro i
    exact (iid_eval _ i).quasiMeasurePreserving.ae
      (c.scalars.mono fun _ hx => congrArg Prod.fst hx)
  filter_upwards [q] with x hx
  intro _ _ i
  exact (orient_len h (c.read ∘ x) i).trans (hx i)

def replay (φ : E → E) (z : State ℝ × Series ℝ) :=
  c.unzip φ (decorateTape z.1.1 z.2)

omit [IsProbabilityMeasure μ] in
lemma replay_meas (ms : Measurable s) (mf : Measurable φ) : Measurable (c.replay φ) :=
  (c.unzip_meas ms mf).comp (by unfold decorateTape;fun_prop)

theorem joint_stationary (ms : Measurable s) (mf : MeasurePreserving φ μ μ)
    (h : ∀ x, s (φ x) = s x) :
    MeasurePreserving (fun z => (z.1,c.replay φ z))
      ((renewal (μ.map s) id).prod (Palm.Line.iid unitLaw))
      ((renewal μ s).map fun p => (observed s p,p.1)) := by
  let : IsProbabilityMeasure (μ.map s) := by
    constructor
    rw [Measure.map_apply ms .univ,preimage_univ,measure_univ]
  have b := decorateState_law (μ.map s)
  have q := c.recover_totals (φ := φ) ms h
  have z : ∀ᵐ x ∂Palm.Line.iid ((μ.map s).prod unitLaw),
      s (c.unzip φ x 0) = (x 0).1 := by
    filter_upwards [(iid_eval _ 0).quasiMeasurePreserving.ae c.scalars] with y hy
    exact (orient_len h (c.read ∘ y) 0).trans (congrArg Prod.fst hy)
  have g := suspend_map (c.unzip_iid ms mf h (ν := μ.map s) rfl)
    (roof_meas measurable_fst) (roof_meas ms) z
  have v : MeasurePreserving (fun p => (observed s p,p.1))
      (renewal μ s) ((renewal μ s).map fun p => (observed s p,p.1)) :=
    ⟨by unfold observed;fun_prop,rfl⟩
  apply (v.comp (g.comp b)).congr (measurable_fst.prodMk (c.replay_meas ms mf.measurable))
  filter_upwards [b.quasiMeasurePreserving.ae q] with x hx
  exact Prod.ext (Prod.ext (funext hx) rfl) rfl

end Compression

end RenewalSymmetry.Segment
