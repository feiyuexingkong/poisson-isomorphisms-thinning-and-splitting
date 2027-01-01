module

public import AllocatedDrop

@[expose] public section

/-!
# Every admissible row has a deterministic equivariant implementation
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

open Rounding CircleRows Pair
variable {a b : ℝ} {z : I → ℕ} {v : I → ℝ}

lemma earns_whole (c : ℝ) (j : I) (e : ∀ i, v i = c * oneAt j i) (B : Set (Cloud S)) :
    F.earns v B = c * (F.comp j).real (single ⁻¹' B) := by
  rw [earns,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),e,oneAt,ite_eq_left rfl,mul_one]
  intro i _ n
  rw [e,oneAt,ite_eq_right n,mul_zero,zero_mul]

variable [StandardBorelSpace S]

theorem flat_rule (o : F.LocalOrders) (h : Charge a b z v) (r : flat z) :
    ∃ L, F.Correct a b z v L := by
  rcases h.integral r with t|⟨j,p,t⟩
  · refine ⟨_,F.empty_rule,fun B _ e => ?_⟩
    rw [F.high_off b B (flat_off r)]
    simp [earns,t,e]
  obtain ⟨K,w,g⟩ := F.vector_one o z j (by omega)
  refine ⟨K,w,fun B mb _ => ?_⟩
  rw [F.high_off b B (flat_off r),zero_add,g B mb,F.earns_whole _ _ t]

theorem row_rule (o : F.LocalOrders) (l : Low (Fintype.card I) a b)
    (h : Charge a b z v) : ∃ L, F.Correct a b z v L := by
  by_cases e : flat z
  · exact F.flat_rule o h e
  exact F.repeated_rule o l h e

end Family
end Tori
end EquivariantThinning
