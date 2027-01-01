module

public import CodeConditional
public import CodeStationaryMarks

@[expose] public section

/-! # Simultaneous conditional product law after stationary reweighting -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


open RenewalSymmetry.Palm RenewalSymmetry.Palm.Line ProbabilityTheory UniversalPoisson.Codes
namespace Compression

variable {μ : Measure E} {s : E → ℝ} {φ : E → E}
variable (c : Compression μ s)

open Classical in
lemma fixed_decoding (ms : Measurable s) (mf : Measurable φ)
    (z : Series ℝ) (K : ℤ → Measure E) [∀ i, IsProbabilityMeasure (K i)]
    (m : ∀ i, MeasurePreserving (fun u => c.read (z i,u)) unitLaw (K i))
    (q : ∀ i, ∀ᵐ u ∂unitLaw, s (c.read (z i,u)) = z i)
    (r : ∀ i, MeasurePreserving φ (K i) (K i)) :
    MeasurePreserving (fun u => c.unzip φ (decorateTape z u))
      (Palm.Line.iid unitLaw) (Measure.infinitePi K) := by
  let f : ℤ → ℝ → E := fun i u =>
    if lookRight id z i then φ (c.read (z i,u)) else c.read (z i,u)
  have p (i : ℤ) : MeasurePreserving (f i) unitLaw (K i) := by
    by_cases d : lookRight id z i
    · simpa only [f,ite_eq_left d,Function.comp_def] using (r i).comp (m i)
    simpa only [f,ite_eq_right d] using m i
  have g : MeasurePreserving (fun u : Series ℝ => fun i => f i (u i))
      (Palm.Line.iid unitLaw) (Measure.infinitePi K) := by
    refine ⟨Measurable.of_eval fun i => (p i).measurable.comp (measurable_pi_apply i),?_⟩
    rw [Palm.Line.iid,Measure.infinitePi_map_pi _ (f := f) (fun i => (p i).measurable)]
    simp only [(p _).map_eq]

  have all : ∀ᵐ u ∂Palm.Line.iid unitLaw, ∀ i, s (c.read (z i,u i)) = z i := by
    rw [ae_all_iff]
    exact fun i => (iid_eval unitLaw i).quasiMeasurePreserving.ae (q i)
  apply g.congr
  · exact (c.unzip_meas ms mf).comp (by unfold decorateTape;fun_prop)
  filter_upwards [all] with u hu
  funext i
  simp only [unzip,orient,lookRight,id_eq,f,decorateTape,comp_apply,hu]
  rfl

variable [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure μ]

/-- From the boundary configuration (all durations and the phase), the
independent uniforms sample the product of the original conditional laws. -/
theorem conditional_product (ms : Measurable s) (mf : MeasurePreserving φ μ μ)
    (h : ∀ x, s (φ x) = s x) :
    ∀ᵐ p ∂renewal (μ.map s) id,
      MeasurePreserving (fun u => c.unzip φ (decorateTape p.1 u))
        (Palm.Line.iid unitLaw)
        (Measure.infinitePi fun i : ℤ => condDistrib id s μ (p.1 i)) := by
  let : IsProbabilityMeasure (μ.map s) := by
    constructor
    rw [Measure.map_apply ms .univ,preimage_univ,measure_univ]
  have hx := (c.fiber ms).and (condition_reflection ms mf h)
  have z (i : ℤ) := (iid_eval (μ.map s) i).quasiMeasurePreserving.ae hx
  apply suspend_ae _ (roof_meas measurable_id)
  filter_upwards [ae_all_iff.mpr z] with y hy
  intro t _
  exact c.fixed_decoding ms mf.measurable y (fun i => condDistrib id s μ (y i)) (fun i => (hy i).1.2.2.1)
    (fun i => (hy i).1.2.2.2.2.mono fun _ hu => hu.1) (fun i => (hy i).2)

end Compression

end RenewalSymmetry.Segment
