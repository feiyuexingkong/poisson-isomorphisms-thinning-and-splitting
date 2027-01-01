module

public import TrialLow

@[expose] public section

/-! # The endpoint discrepancy and the sum of the proper discrepancies -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Trial

variable {S : Type*} [MeasurableSpace S] [MeasurableEq S]
  {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν] {n : ℕ} {P : ℝ}
  {L R : Side n} {W : Batch S n P} {D : Decision ν ∅ n (Slot n)} {U : Set (Cloud S)}

theorem Implements.error (r : Implements W D) (H : Partners L R)
    (fallback : LabelRule S n) (hu : MeasurableSet U) (t v : Slot n → ℝ)
    (zero : v L.all = 0)
    (cells : ∀ k, 0 < (R.size k).val →
      (∫ z, W.w k z * score U (z ∘ L.port k) ∂iid ν n) =
        t k * base ν U (L.size k) + v k) :
    outcome ν P (D.respond L fallback) U - target ν t L U =
      P * D.cell L U L.all - t L.all * base ν U n + ∑ k, v k := by
  have e (k : Slot n) : P * D.cell L U k = t k * base ν U (L.size k) + v k +
      if k = L.all then P * D.cell L U L.all - t L.all * base ν U n else 0 := by
    by_cases h : k = L.all
    · subst k
      rw [zero,ite_eq_left rfl,L.all_size]
      ring
    have hk : 0 < (R.size k).val := Nat.pos_of_ne_zero (fun a => h (H.eq_all a))
    rw [ite_eq_right h,add_zero,r.proper_cell H hu k hk,cells k hk]
  rw [outcome,D.response_integral L U fallback hu,Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k _ => e k),Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp only [target,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

end Trial
end FinitePoissonSplitting
