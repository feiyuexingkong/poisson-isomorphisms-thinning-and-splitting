module

public import Dispatch
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-!
# A Borel decoder using only the stored prefix maps

The input of the decoder consists of the requested rate, a sequence
of ancestor volumes and the integer-valued allocation records.
Its value is defined even for invalid records.
-/

open MeasureTheory Set Filter Function Metric Bornology
open scoped NNReal ENNReal Topology

noncomputable section
namespace UniversalPoisson
namespace Rain
open Config

open Classical in
def eventualValue (a : ℕ → ℕ) : ℕ :=
  if h : ∃ j, ∀ᶠ k in atTop, a k = j then h.choose else 0

theorem eventualValue_eq {a : ℕ → ℕ} {j : ℕ} (h : ∀ᶠ k in atTop, a k = j) :
    eventualValue a = j := by
  have ex : ∃ i, ∀ᶠ k in atTop, a k = i := ⟨j,h⟩
  obtain ⟨_,hk,he⟩ := (ex.choose_spec.and h).exists
  rw [eventualValue,dite_eq_left ex]
  exact hk.symm.trans he

theorem eventualValue_meas : Measurable eventualValue := by
  classical
  apply measurable_of_Ioi
  intro i
  have he : eventualValue ⁻¹' Ioi i =
      ⋃ j : ℕ, ⋃ _ : i < j, ⋃ n : ℕ, ⋂ k : ℕ, ⋂ _ : n ≤ k, {a : ℕ → ℕ | a k = j} := by
    ext a
    simp only [mem_preimage,mem_Ioi,mem_iUnion,mem_iInter,mem_ofPred_eq,
      exists_prop, ← eventually_atTop]
    constructor
    · intro hi
      by_cases h : ∃ j, ∀ᶠ k in atTop, a k = j
      · obtain ⟨j,hj⟩ := h
        rw [eventualValue_eq hj] at hi
        exact ⟨j,hi,hj⟩
      · rw [eventualValue,dite_eq_right h] at hi
        exact (Nat.not_lt_zero i hi).elim
    · rintro ⟨j,hj,h⟩
      rwa [eventualValue_eq h]
  rw [he]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  have h : Measurable (fun a : ℕ → ℕ => a k) := measurable_pi_apply k
  exact h (measurableSet_singleton j)

abbrev Table := ℕ → ℕ → ℕ

def decode (r : ℝ) (v : ℕ → ℝ) (D : Table) : ℕ :=
  eventualValue fun k => D k ⌊r * v k⌋₊

theorem decode_meas :
    Measurable (fun z : ℝ × (ℕ → ℝ) × Table => decode z.1 z.2.1 z.2.2) := by
  have sel : Measurable (fun z : (ℕ → ℕ) × ℕ => z.1 z.2) :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  apply eventualValue_meas.comp
  apply measurable_pi_iff.mpr
  intro k
  have a : Measurable (fun z : ℝ × (ℕ → ℝ) × Table => z.2.2 k) :=
    (measurable_pi_apply k).comp measurable_snd.snd
  have b : Measurable (fun z : ℝ × (ℕ → ℝ) × Table => ⌊z.1 * z.2.1 k⌋₊) :=
    Measurable.nat_floor (by fun_prop)
  exact sel.comp (a.prodMk b)

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {η : Measure E} {ρ : Measure (Config (E × ℝ))}

def record (A : ℕ → Set E) (B : Set E) (x : Config (E × ℝ)) : Table :=
  fun k => dispatch (A k) B x

theorem record_meas (P : Poisson (base η) 1 ρ) {A : ℕ → Set E} {B : Set E}
    (ma : ∀ k, MeasurableSet (A k)) (ba : ∀ k, IsBounded (A k))
    (mb : MeasurableSet B) (sub : ∀ k, B ⊆ A k) :
    Measurable (record A B) :=
  measurable_pi_iff.mpr fun k => measurable_pi_iff.mpr fun n =>
    dispatch_meas P (ma k) (ba k) (sub k) mb n

theorem record_recovers (P : Poisson (base η) 1 ρ) {A : ℕ → Set E} {B : Set E}
    (ma : ∀ k, MeasurableSet (A k)) (ba : ∀ k, IsBounded (A k))
    (hg : ∀ k, (2:ℝ)^k ≤ η.real (A k))
    (mb : MeasurableSet B) (sub : ∀ k, B ⊆ A k) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂ρ, decode r (fun k => η.real (A k)) (record A B x) = arrivals B r x :=
  (recover_count P ma ba hg mb sub hr).mono fun _ h => eventualValue_eq h

end Rain
end UniversalPoisson
