module

public import CodeJoint
public import Mathlib.Probability.Kernel.Composition.Prod

@[expose] public section

/-! # Disintegration at all observed boundaries, including the stationary phase -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


open RenewalSymmetry.Palm RenewalSymmetry.Palm.Line ProbabilityTheory UniversalPoisson.Codes
open scoped ProbabilityTheory

/-- Identify a conditional distribution from the actual joint law of a
parameter and the output of a sampler driven by an independent source. -/
theorem conditional_sampler [StandardBorelSpace E] [Nonempty E]
    {X T U : Type*} [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace U]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure T} {P : Measure U}
    [IsProbabilityMeasure P] {t : X → T} {v : X → E} {f : T × U → E}
    (mt : Measurable t) (mv : Measurable v) (mf : Measurable f)
    (m : MeasurePreserving (fun z => (z.1,f z)) (ν.prod P) (μ.map fun x => (t x,v x))) :
    ∀ᵐ y ∂ν, condDistrib v t μ y = P.map (fun u => f (y,u)) := by
  have p : MeasurePreserving Prod.fst (ν.prod P) ν := measurePreserving_fst
  have eq : μ.map t = ν := by
    have h := congrArg (fun ρ : Measure (T × E) => ρ.map Prod.fst) m.map_eq
    have pair : Measurable (fun x => (t x,v x)) := mt.prodMk mv
    rw [Measure.map_map measurable_fst m.measurable,Measure.map_map measurable_fst pair] at h
    exact h.symm.trans p.map_eq
  let K := (Kernel.id ×ₖ Kernel.const T P).map f
  have e (y : T) : K y = P.map (fun u => f (y,u)) := by
    unfold K
    rw [Kernel.map_apply _ mf,Kernel.prod_apply,Kernel.id_apply,
      Kernel.const_apply,Measure.dirac_prod,Measure.map_map mf measurable_prodMk_left]
    rfl
  let : IsMarkovKernel K := by
    constructor
    intro y
    rw [e y]
    constructor
    rw [Measure.map_apply (show Measurable (fun u => f (y,u)) from
      mf.comp measurable_prodMk_left) .univ,preimage_univ,measure_univ]

  let : IsFiniteMeasure ν := by rw [← eq];infer_instance
  have j : μ.map (fun x => (t x,v x)) = μ.map t ⊗ₘ K := by
    rw [eq,← m.map_eq]
    ext A ma
    rw [Measure.map_apply m.measurable ma,Measure.prod_apply (m.measurable ma),
      Measure.compProd_apply ma]
    apply lintegral_congr
    intro y
    rw [e,Measure.map_apply (show Measurable (fun u => f (y,u)) from
      mf.comp measurable_prodMk_left) (measurable_prodMk_left ma)]
    rfl
  have a := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable mt mv j
  rw [eq] at a
  exact a.mono fun y hy => hy.trans (e y)

namespace Compression

variable [StandardBorelSpace E] [Nonempty E] {μ : Measure E}
    [IsProbabilityMeasure μ] {s : E → ℝ} {φ : E → E}

/-- Conditioning on the entire observed unmarked configuration, including
the position of zero inside the current interval, gives a product over all
integer indices. There is no extra length bias within any fixed-duration fiber. -/
theorem stationary_conditional (c : Compression μ s) (ms : Measurable s)
    (mf : MeasurePreserving φ μ μ) (h : ∀ x, s (φ x) = s x)
    (p : ∀ᵐ x ∂μ, 0 < s x) (ht : mean μ s ≠ ∞) :
    letI := renewal_probability ms p ht
    ∀ᵐ z ∂renewal (μ.map s) id,
      condDistrib Prod.fst (observed s) (renewal μ s) z =
        Measure.infinitePi (fun i : ℤ => condDistrib id s μ (z.1 i)) := by
  let := renewal_probability ms p ht
  have m : Measurable (observed s) := by unfold observed;fun_prop
  have a := conditional_sampler m measurable_fst (c.replay_meas ms mf.measurable)
    (c.joint_stationary ms mf h)
  filter_upwards [a,c.conditional_product ms mf h] with z hz hy
  exact hz.trans hy.map_eq

end Compression

end RenewalSymmetry.Segment
