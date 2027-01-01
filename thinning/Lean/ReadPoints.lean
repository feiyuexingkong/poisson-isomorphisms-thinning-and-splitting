module

public import ObservedRates

@[expose] public section

/-!
# Singleton observations and empty mass from the pair class
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Flow TV

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

open IIDCloud Pair Necessity Counts

lemma singleton_event (i : I) : F.observed {some i} = onPoints {x | F.label x = i} := by
  ext C
  by_cases h : C.card = 1
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show C.pts.card = 1 from h)
    have e : C = single x := Cloud.ext hx
    rw [e]
    simp [observed,destination_single]
  · simp [observed,F.destination_other h,onPoints,h]

lemma none_event (C : Cloud S) : C ∈ F.observed {none} ↔ C.card ≠ 1 := by
  by_cases h : C.card = 1
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show C.pts.card = 1 from h)
    have e : C = single x := Cloud.ext hx
    rw [e]
    simp [observed,destination_single]
  · simp [observed,F.destination_other h,h]

lemma read_mass (T : Cloud S → Cloud S) (i : I) :
    mass F.law (limitPair T) (F.observed {some i}) =
      pointProb F.law 2 (T ⁻¹' onPoints {x | F.label x = i}) := by
  rw [F.singleton_event]
  refine congrArg (iid F.law 2).real ?_
  ext x
  simp only [mem_preimage,limitPair]
  split
  · rfl
  · rename_i e
    exact iff_of_false points_empty (fun k => e k.1)

variable {F} {p q : Counts.Seq} {T : Cloud S → Cloud S}

lemma empty_mass (h : ∀ᵐ x ∂iid F.law 2, (T (sample x)).card < 2) :
    mass F.law (limitPair T) (F.observed {none}) =
      pointProb F.law 2 (T ⁻¹' small S 1) := by
  apply measureReal_congr
  filter_upwards [h] with x hx
  change (limitPair T x ∈ F.observed {none}) ↔ (T (sample x)).card < 1
  rw [F.none_event,limitPair]
  split
  · rename_i e
    omega
  · rename_i e
    exact iff_of_true (by simp) (by omega)

variable [StandardBorelSpace S]

lemma read_empty_bound (hp : Law p) (hq : Law q) (ht : Thinning F.G T)
    (law : (process F.law p).map T = process F.law q)
    (e : q 1 < p 1) (e' : q 2 < p 2) :
    p 0 + p 1 + p 2 * mass F.law (limitPair T) (F.observed {none}) ≤ q 0 := by
  have h := before_bound (incoming_nonneg hp) (incoming_sum hp hq ht law 1) 3
  have a := incoming_low (ν := F.law) (p := p) ht (show 0 < (1:ℕ) by decide)
  have b : pointProb F.law 1 (T ⁻¹' small S 1) = 1 := point_one (excess_drop hp hq ht law e)
  simp only [before_succ,before_zero,zero_add,a] at h
  rw [incoming,incoming,b,mul_one] at h
  rw [empty_mass (excess_drop hp hq ht law e')]
  exact h

end Family
end Tori
end EquivariantThinning
