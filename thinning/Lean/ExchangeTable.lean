module

public import ExchangeCost

@[expose] public section

/-!
# A repaired matrix with exact row sums and the prescribed all-circle decisions
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Repair

variable {I L : Type*} [Fintype I] [Fintype L] {c : L}

variable {w : L → ℝ} {p : Proper I → ℝ} {D : Plain I c → Proper I}

def adjust (x : Plain I c) (s r : Proper I) (y : I → L) (b : Proper I) :=
  unitAt x.val y * (unitAt s b - unitAt r b) + exchange x s r y b

def table (w : L → ℝ) (p : Proper I → ℝ) (D : Plain I c → Proper I) (y : I → L)
    (b : Proper I) :=
  mass w y * p b +
    ∑ x, mass w x.val * ∑ r, p r * adjust x (D x) r y b

omit [Fintype L] in
lemma unit_sum {X : Type*} [Fintype X] (a : X) : ∑ b, unitAt a b = 1 := by
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · exact ite_eq_left rfl
  · exact fun _ _ n => ite_eq_right n

omit [Fintype L] in
lemma adjust_sum (x : Plain I c) (s r : Proper I) (y : I → L) :
    ∑ b, adjust x s r y b = 0 := by
  simp only [adjust,Finset.sum_add_distrib,exchange_zero,← Finset.mul_sum,
    Finset.sum_sub_distrib,unit_sum,sub_self,mul_zero,add_zero]

lemma table_row (w : L → ℝ) (D : Plain I c → Proper I) (q : ∑ r, p r = 1) (y : I → L) :
    ∑ b, table w p D y b = mass w y := by
    simp only [table,Finset.sum_add_distrib,← Finset.mul_sum,q,mul_one]
    rw [add_eq_left,Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Finset.mul_sum,Finset.sum_comm]
    simp only [← Finset.mul_sum,adjust_sum,mul_zero,Finset.sum_const_zero]

omit [Fintype L] in
lemma pure_off (x z : Plain I c) (s r b : Proper I) : exchange x s r z.val b = 0 :=
  exchange_off x s r (fun i e => z.property i ((congrFun e i).trans (fresh_at x i))) b

lemma table_pure (w : L → ℝ) (D : Plain I c → Proper I) (q : ∑ r, p r = 1)
    (z : Plain I c) (b : Proper I) : table w p D z.val b = mass w z.val * unitAt (D z) b := by
  have f : (∑ r, p r * unitAt r b) = p b := by
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · rw [show unitAt b b = 1 from ite_eq_left rfl,mul_one]
    · intro i _ n
      rw [show unitAt i b = 0 from ite_eq_right n.symm,mul_zero]
  rw [table,Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · simp only [adjust,pure_off,show unitAt z.val z.val = 1 from ite_eq_left rfl,
      one_mul,add_zero,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,q,f]
    ring
  · intro x _ n
    have e : z.val ≠ x.val := fun t => n (Subtype.ext t.symm)
    simp only [adjust,pure_off,show unitAt x.val z.val = 0 from ite_eq_right e,
      zero_mul,add_zero,mul_zero,Finset.sum_const_zero]

lemma table_other (w : L → ℝ) (p : Proper I → ℝ) (D : Plain I c → Proper I) {y : I → L}
    {i : I} (h : y i = c) (b : Proper I) :
    table w p D y b = mass w y * p b +
      ∑ x ∈ parents c y, mass w x.val * ∑ r, p r * exchange x (D x) r y b := by
  have e (x : Plain I c) : unitAt x.val y = 0 :=
    ite_eq_right (fun t => x.property i ((congrFun t i).symm.trans h))
  simp only [table,adjust,e,zero_mul,zero_add]
  congr 1
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro x _ t
  have a : ∀ j, y ≠ fresh x j := fun j r => t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,r⟩)
  simp only [exchange_off x _ _ a,mul_zero,Finset.sum_const_zero]

end EquivariantThinning.Tori.Late.Repair
