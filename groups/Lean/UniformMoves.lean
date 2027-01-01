module

public import Capacity

@[expose] public section

/-!
# Nonnegativity under simultaneous finite moves

The negative contributions occur in three mutually disjoint regions.
At a source there is exactly one outgoing charge. The other two regions
are a single column and an axis segment, covered by the capacity bounds.
-/

open Real FinitePoissonSplitting

noncomputable section
namespace PoissonGroups

lemma term_lower (s : Finset ℕ) (k : ℕ) {f : ℕ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (h1 : -a ≤ f k) (h0 : ∀ j, j ≠ k → 0 ≤ f j) :
    -a ≤ ∑ j ∈ s, f j := by
  by_cases hk : k ∈ s
  · rw [← Finset.add_sum_erase _ _ hk]
    exact le_add_of_le_of_nonneg h1 (Finset.sum_nonneg fun j hj =>
      h0 _ (Finset.mem_erase.mp hj).1)
  exact (neg_nonpos.mpr ha).trans (Finset.sum_nonneg fun j hj => h0 j (by
    rintro rfl
    exact hk hj))

lemma atom_nonneg (i j x y : ℕ) : 0 ≤ atom i j x y := by
  unfold atom
  split <;> norm_num

lemma smallChange_off (a b : ℝ) (m x y : ℕ) (h : 2*m < x ∨ m+1 < y) :
    smallChange a b m x y = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hs : 0 < j ∧ i+j ≤ m
  · have z (p q : ℕ) (p0 : p ≤ 2*m) (q0 : q ≤ m+1) : atom p q x y = 0 :=
      ite_eq_right (by omega)
    rw [changeSix,z (i+j) 0 (by omega) (by omega),z i (m+1) (by omega) (by omega),
      z (i+(m+1)) j (by omega) (by omega),z i j (by omega) (by omega),
      z (i+j) (m+1) (by omega) (by omega),z (i+(m+1)) 0 (by omega) (by omega)]
    ring
  rw [wt,ite_eq_right hs,zero_mul]

lemma smallChange_source (a b : ℝ) (m x y : ℕ) (hx : x ≤ m) (hy : 0 < y)
    (hy' : y ≤ m) :
    smallChange a b m x y = -wt a b m x y := by
  unfold smallChange
  have he (i j : ℕ) : changeSix (m+1) i j x y = -atom i j x y := by
    simp [changeSix,atom,show y ≠ 0 by omega,show y ≠ m+1 by omega,
      show x ≠ i+(m+1) by omega]
  simp_rw [he]
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_range.mpr (by omega))]
  · rw [Finset.sum_eq_single_of_mem y (Finset.mem_range.mpr (by omega))]
    · simp [atom]
    · intro j _ hj
      simp [atom,hj.symm]
  · intro i _ hi
    simp [atom,hi.symm]

variable {a b : ℝ} {m : ℕ}

namespace Adequate
variable (h : Adequate a b m)
include h

lemma change_lower (i j x y : ℕ) :
    -wt a b m i j ≤ wt a b m i j * changeSix (m+1) i j x y := by
  by_cases hs : 0 < j ∧ i+j ≤ m
  · have l : -1 ≤ changeSix (m+1) i j x y := by
      have h1 := atom_nonneg (i+j) 0 x y
      have h2 := atom_nonneg i (m+1) x y
      have h3 := atom_nonneg (i+(m+1)) j x y
      have le : atom i j x y + atom (i+j) (m+1) x y + atom (i+(m+1)) 0 x y ≤ 1 := by
        unfold atom
        split_ifs <;> norm_num <;> omega
      unfold changeSix
      linarith
    simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left l (wt_nonneg h.cpos.le h.dpos.le m i j)
  simp [wt,hs]

lemma change_pos (i j x y : ℕ)
    (avoid : 0 < j → i+j ≤ m →
      ¬(x=i ∧ y=j) ∧ ¬(x=i+j ∧ y=m+1) ∧ ¬(x=i+(m+1) ∧ y=0)) :
    0 ≤ wt a b m i j * changeSix (m+1) i j x y := by
  by_cases hs : 0 < j ∧ i+j ≤ m
  · obtain ⟨q1,q2,q3⟩ := avoid hs.1 hs.2
    refine mul_nonneg (wt_nonneg h.cpos.le h.dpos.le _ _ _) ?_
    unfold changeSix
    rw [show atom i j x y = 0 from ite_eq_right q1,show atom (i+j) (m+1) x y = 0 from ite_eq_right q2,
      show atom (i+(m+1)) 0 x y = 0 from ite_eq_right q3,add_zero,add_zero,sub_zero]
    exact add_nonneg (add_nonneg (atom_nonneg ..) (atom_nonneg ..)) (atom_nonneg ..)
  simp [wt,hs]

lemma change_nonneg (x y : ℕ) : 0 ≤ expTerm a x * expTerm b y + smallChange a b m x y := by
  have wa := h.cpos
  have wb := h.dpos
  have wp := mul_nonneg (expTerm_pos wa x).le (expTerm_pos wb y).le
  by_cases col : y=m+1
  · subst y
    rw [add_comm]
    apply neg_le_iff_add_nonneg.mp
    unfold smallChange
    apply (neg_le_neg (h.columns x)).trans
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    refine term_lower _ (x-i) (wt_nonneg wa.le wb.le _ _ _) (h.change_lower ..) ?_
    intro j hj
    apply h.change_pos
    omega
  by_cases axis : y=0 ∧ m<x
  · obtain ⟨rfl,hx⟩ := axis
    rw [expTerm_zero,mul_one]
    rw [add_comm]
    apply neg_le_iff_add_nonneg.mp
    unfold smallChange
    have le := h.rows (x-(m+1))
    rw [Nat.sub_add_cancel hx] at le
    refine (neg_le_neg le).trans (term_lower _ (x-(m+1))
      (Finset.sum_nonneg fun _ _ => wt_nonneg wa.le wb.le _ _ _) ?_ ?_)
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun _ _ => h.change_lower ..
    · intro i hi
      apply Finset.sum_nonneg
      intro j _
      apply h.change_pos
      omega
  by_cases source : x ≤ m ∧ 0 < y ∧ y ≤ m
  · rw [smallChange_source _ _ _ _ _ source.1 source.2.1 source.2.2,wt]
    split <;> linarith
  apply add_nonneg wp
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  apply h.change_pos
  omega

end Adequate
end PoissonGroups
