module

public import UniformMoves

@[expose] public section

/-!
# The simultaneous count plan at every cutoff

Combining the finite six-cell changes with the two tail corrections
gives the three prescribed projections and the endpoint slack under
the scale in the compact-space theorem.
-/

open Real FinitePoissonSplitting

noncomputable section
namespace PoissonGroups

def adjusted (a b : ℝ) (m : ℕ) : Table := fun i j =>
  expTerm a i * expTerm b j + shift a i j + shift b j i + smallChange a b m i j

variable {a b : ℝ} {m : ℕ}

lemma shift_vanish {c : ℝ} {i : ℕ} (hi : (i:ℝ)+2 ≤ c) (j : ℕ) :
    shift c i j = 0 := by
  have a := charge_zero (c := c) (i := i) (by linarith)
  have b := charge_zero (c := c) (i := i+1) (by push_cast; linarith)
  have e := charge_zero (c := c) (i := i+2) (by push_cast; linarith)
  match j with
  | 0 | 1 | 2 | _ + 3 => simp [shift,a,b,e]

namespace Adequate
variable (h : Adequate a b m)
include h

lemma adjusted_row (i : ℕ) :
    HasSum (adjusted a b m i) (exp b * expTerm a i) := by
  have p := ((((expTerm_hasSum b).mul_left (expTerm a i)).add (shift_row a i)).add
    (shift_col h.dmin i)).add (smallChange_row a b m i)
  rw [add_zero,add_zero,add_zero,mul_comm (expTerm a i)] at p
  exact p

lemma adjusted_col (j : ℕ) :
    HasSum (fun i => adjusted a b m i j) (exp a * expTerm b j) := by
  have p := ((((expTerm_hasSum a).mul_right (expTerm b j)).add (shift_col h.cmin j)).add
    (shift_row b j)).add (smallChange_col a b m j)
  rw [add_zero,add_zero,add_zero] at p
  exact p

lemma adjusted_diag (n : ℕ) : diag (adjusted a b m) n = expTerm (a+b) n := by
  unfold adjusted
  rw [diag_add,diag_add,diag_add,diag_flip (shift b),shift_diag h.cmin,shift_diag h.dmin,
    smallChange_diag,add_zero,add_zero,add_zero]
  exact expTerm_add a b n

lemma short {i : ℕ} (hi : i ≤ 2*m) : (i:ℝ) + 2 ≤ b := by
  have hi' : (i:ℝ) ≤ 2*m := by exact_mod_cast hi
  linarith [h.two]

lemma adjusted_inner {i j : ℕ} (hi : i ≤ 2*m) (hj : j ≤ 2*m) :
    adjusted a b m i j = expTerm a i * expTerm b j + smallChange a b m i j := by
  rw [adjusted,shift_vanish ((h.short hi).trans h.order),shift_vanish (h.short hj),
    add_zero,add_zero]

lemma adjusted_nonneg (i j : ℕ) : 0 ≤ adjusted a b m i j := by
  have cut := h.cutoff
  by_cases hi : 2*m < i
  · rw [adjusted,smallChange_off _ _ _ _ _ (.inl hi),
      shift_right b j (by omega),add_zero,add_zero]
    exact h.toScale.shift_nonneg _ _
  by_cases hj : 2*m < j
  · rw [adjusted,smallChange_off _ _ _ _ _ (.inr (by omega)),
      shift_vanish ((h.short (not_lt.mp hi)).trans h.order),add_zero,add_zero,mul_comm]
    exact (h.toScale.swap h.order).shift_nonneg _ _
  rw [h.adjusted_inner (not_lt.mp hi) (not_lt.mp hj)]
  exact h.change_nonneg _ _

lemma adjusted_intact (n : ℕ) (hn : n ≤ m) :
    adjusted a b m n 0 = expTerm (a+b) n := by
  rw [← h.adjusted_diag,diag,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega)),
    Nat.sub_self]
  intro i hi hin
  have := Finset.mem_range.mp hi
  rw [h.adjusted_inner (by omega) (by omega),
    smallChange_source a b m i (n-i) (by omega) (by omega) (by omega),wt,ite_eq_left (by omega)]
  exact add_neg_cancel _

lemma adjusted_strict : adjusted a b m (m+1) 0 < expTerm (a+b) (m+1) := by
  have cut := h.cutoff
  have wa := h.cpos
  have wb := h.dpos
  have neg : smallChange a b m (m+1) 0 ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    apply Finset.sum_nonpos
    intro j _
    by_cases hs : 0 < j ∧ i+j ≤ m
    · apply mul_nonpos_of_nonneg_of_nonpos (wt_nonneg wa.le wb.le _ _ _)
      unfold changeSix
      rw [show atom (i+j) 0 (m+1) 0 = 0 from ite_eq_right (by omega),
        show atom i (m+1) (m+1) 0 = 0 from ite_eq_right (by omega),
        show atom (i+(m+1)) j (m+1) 0 = 0 from ite_eq_right (by omega),add_zero,add_zero]
      exact sub_nonpos.mpr
        (add_nonneg (add_nonneg (atom_nonneg ..) (atom_nonneg ..)) (atom_nonneg ..))
    simp [wt,hs]
  rw [h.adjusted_inner (by omega) (by omega),expTerm_zero,mul_one]
  refine (add_le_of_nonpos_right neg).trans_lt ?_
  exact div_lt_div_of_pos_right
    (pow_lt_pow_left₀ (show a < a+b by linarith) wa.le (Nat.succ_ne_zero m)) (by positivity)

lemma adjusted_left (i : ℕ) (hi : a < i) : adjusted a b m i 0 = 0 := by
  have big : 2*m < i := lt_of_not_ge fun le => by linarith [h.short le,h.order]
  rw [adjusted,smallChange_off _ _ _ _ _ (.inl big),shift_left h.dmin (by decide),
    shift_axis hi,expTerm_zero]
  ring

lemma adjusted_right (j : ℕ) (hj : b < j) : adjusted a b m 0 j = 0 := by
  have cut := h.cutoff
  have big : 2*m < j := lt_of_not_ge fun le => by linarith [h.short le]
  rw [adjusted,smallChange_off _ _ _ _ _ (.inr (by omega)),shift_left h.cmin (by decide),
    shift_axis hj,expTerm_zero]
  ring

def plan (h : Adequate a b m) : CountPlan a b m where
  t := adjusted a b m
  nonneg := h.adjusted_nonneg
  row := h.adjusted_row
  col := h.adjusted_col
  diagonal := h.adjusted_diag
  intact := h.adjusted_intact
  strict := h.adjusted_strict
  left_slack i hi := h.toScale.endpoint_gap (le_of_not_gt fun gt =>
    hi.ne' (h.adjusted_left i gt))
  right_slack j hj := by
    rw [add_comm a b]
    exact (h.toScale.swap h.order).endpoint_gap (le_of_not_gt fun gt =>
      hj.ne' (h.adjusted_right j gt))

lemma plan_far {i j : ℕ} (hi : a < i) (hj : b < j) :
    h.plan.t i j = expTerm a i * expTerm b j := by
  have cut := h.cutoff
  have left : 2*m < i := lt_of_not_ge fun le => by linarith [h.short le,h.order]
  have right : 2*m < j := lt_of_not_ge fun le => by linarith [h.short le]
  change adjusted a b m i j = _
  rw [adjusted,smallChange_off _ _ _ _ _ (.inl left),
    shift_right a i (by omega),shift_right b j (by omega)]
  ring

end Adequate
end PoissonGroups
