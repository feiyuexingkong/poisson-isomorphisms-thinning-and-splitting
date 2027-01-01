module

public import PoissonRecord

@[expose] public section

/-!
# Uniform sampling in a moving Borel set

The window need not be bounded uniformly in the parameter. No law
on the parameter space, or measurable choice of conditional versions
for individual windows, occurs in this construction.
-/
open MeasureTheory Set Function Filter ProbabilityTheory Bornology
open scoped ENNReal NNReal
noncomputable section
namespace UniversalPoisson.Codes

variable {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]

structure Cells (η : Measure E) (A : T → Set E) : Prop where
  graph : MeasurableSet {p : T × E | p.2 ∈ A p.1}
  pos : ∀ t, η (A t) ≠ 0
  finite : ∀ t, η (A t) ≠ ∞

variable {η : Measure E} {A : T → Set E} (h : Cells η A)
namespace Cells

include h in
theorem cell (t : T) : MeasurableSet (A t) := h.graph.preimage measurable_prodMk_left

variable [SFinite η]

include h in
theorem volume_meas : Measurable (fun t => η (A t)) :=
  measurable_measure_prodMk_left h.graph

include h in
theorem normalized_meas : Measurable (fun t => normalized η (A t)) := by
  apply Measure.measurable_of_measurable_coe
  intro B hb
  have m : Measurable (fun t => η (B ∩ A t)) :=
    measurable_measure_prodMk_left ((hb.preimage measurable_snd).inter h.graph)
  simp only [normalized,smul_apply,Measure.restrict_apply hb,smul_eq_mul]
  exact h.volume_meas.inv.mul m

def kernel (h : Cells η A) : Kernel T E := ⟨_,h.normalized_meas⟩

instance : IsMarkovKernel h.kernel :=
  ⟨fun t => normalized_probability (h.pos t) (h.finite t)⟩

variable [NullSingletonClass η] [StandardBorelSpace E]

instance (t : T) : NullSingletonClass (h.kernel t) := by
  constructor
  intro z
  change normalized η (A t) {z} = 0
  rw [normalized,smul_apply,smul_eq_mul,Measure.restrict_apply (measurableSet_singleton _)]
  have hz : η ({z} ∩ A t) = 0 := measure_mono_null inter_subset_left (measure_singleton z)
  rw [hz,mul_zero]

variable [Nonempty E]

def code (h : Cells η A) : Code T E (fun t => normalized η (A t)) := kernelCode h.kernel

end Cells
end UniversalPoisson.Codes
