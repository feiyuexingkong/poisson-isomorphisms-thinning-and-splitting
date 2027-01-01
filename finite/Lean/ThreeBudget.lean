module

public import ThreeMoves
public import Endpoint

@[expose] public section

/-!
# Endpoint costs at all rates c ≥ 3 near the diagonal

At size three we use the actual mass on the axis. The simpler bound
using three times the input mass would fail for c = 3.
-/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting

variable {a b c d u : ℝ} {n : ℕ}

theorem exp_three_lower : 20 < exp 3 := by
  have h : 2718/1000 < exp 1 := by
    have t := (abs_le.mp (exp_bound (x := 1) (by norm_num) (show 0 < 8 by norm_num))).1
    norm_num [Finset.sum_range_succ,Nat.factorial] at t
    linarith
  have f := pow_lt_pow_left₀ h (by norm_num) (by decide : (3:ℕ) ≠ 0)
  rw [← exp_natCast_mul] at f
  norm_num at f
  linarith

theorem exp_comp_lower : 268/100 < exp (999/1000) := by
  have h : 27/10 < exp 1 := by
    have t := (abs_le.mp (exp_bound (x := 1) (by norm_num) (show 0 < 8 by norm_num))).1
    norm_num [Finset.sum_range_succ,Nat.factorial] at t
    linarith
  have x : 999/1000 ≤ exp (-(1/1000)) := by linarith [add_one_le_exp (-(1/1000))]
  have m := mul_le_mul h.le x (by norm_num) (exp_pos _).le
  rw [← exp_add,show (1:ℝ) + -(1/1000) = 999/1000 by norm_num] at m
  linarith

theorem comp_pow (hn : 4 ≤ n) :
    3 * (2001/1000:ℝ)^n ≤ (268/100)^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ,pow_succ,← mul_assoc]
    exact mul_le_mul ih (by norm_num) (by positivity) (by positivity)

theorem ComparableRates.exp_margin (h : ComparableRates c d)
    (l : (n:ℝ) ≤ c) (k : n ≠ 3) :
    3 * (2001/1000:ℝ)^n ≤ exp d := by
  by_cases hn : 4 ≤ n
  · have r := pow_le_pow_left₀ (show (0:ℝ) ≤ 268/100 by norm_num) exp_comp_lower.le n
    rw [← exp_natCast_mul] at r
    exact (comp_pow hn).trans (r.trans (exp_le_exp.mpr (by linarith [h.c_le,h.hi])))
  have q := exp_three_lower.trans_le (exp_le_exp.mpr h.hi)
  have w : n ≤ 2 := by omega
  interval_cases n <;> norm_num <;> linarith

theorem ComparableRates.input_margin (h : ComparableRates c d) (n : ℕ) :
    expTerm (c+d) n ≤ (2001/1000:ℝ)^n * expTerm c n := by
  unfold expTerm
  rw [← mul_div_assoc,← mul_pow]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (add_pos h.pos h.flip.pos).le (by linarith [h.d_le]) n) (by positivity)

theorem ComparableRates.cost_three (h : ComparableRates c d)
    (ht : u ≤ expTerm c 3 + charge c 4 + c) :
    2 * expTerm (c+d) 3 + u ≤ exp d * expTerm c 3 := by
  have p := h.pos
  have e : 20*(d-2) ≤ exp d := by
    have m := mul_le_mul exp_three_lower.le (add_one_le_exp (d-3)) (by linarith [h.hi])
      (exp_pos _).le
    rw [← exp_add,show 3+(d-3) = d by ring] at m
    linarith
  have s : 2*(2001/1000:ℝ)^3 + 1 + 3/4*c + 2/3 ≤ exp d := by
    linarith [h.hi,h.c_le]
  have v : c ≤ 2/3 * expTerm c 3 := by
    norm_num [expTerm,Nat.factorial]
    have m := pow_le_pow_left₀ (show (0:ℝ) ≤ 3 by norm_num) h.lo 2
    linarith [mul_le_mul_of_nonneg_left m p.le]
  have g : 4 * expTerm c 4 = c * expTerm c 3 := by
    have hs := expTerm_succ c 3
    norm_num at hs
    exact hs
  linarith [mul_le_mul_of_nonneg_right s (expTerm_pos p 3).le,h.input_margin 3,
    charge_four h.lo]

theorem ComparableRates.cost (h : ComparableRates c d) (l : (n:ℝ) ≤ c)
    (ht : u ≤ expTerm (c+d) n) (m : n = 3 → u ≤ expTerm c 3 + charge c 4 + c) :
    2 * expTerm (c+d) n + u ≤ exp d * expTerm c n := by
  by_cases e : n = 3
  · subst n
    exact h.cost_three (m rfl)
  have r := mul_le_mul_of_nonneg_right (h.exp_margin l e) (expTerm_pos h.pos n).le
  linarith [h.input_margin n]

theorem nearTable_left (h : ComparableRates a b) (l : a < (n:ℝ)) :
    nearTable a b n 0 = 0 := by
  have k : 3 < n := by
    have u : (3:ℝ) < n := by linarith [h.lo]
    exact_mod_cast u
  rw [nearTable, triple_left b k, small_shift_left h.hi (by decide),shift_axis l,expTerm_zero]
  ring

theorem nearTable_right (h : ComparableRates a b) (l : b < (n:ℝ)) :
    nearTable a b 0 n = 0 := by
  have k : 3 < n := by
    have u : (3:ℝ) < n := by linarith [h.hi]
    exact_mod_cast u
  rw [nearTable, triple_right b _ k, small_shift_left h.lo (by decide),shift_axis l,expTerm_zero]
  ring

theorem nearTable_budget_left (h : ComparableRates a b) (o : b ≤ a)
    (p : 0 < nearTable a b n 0) :
    2 * expTerm (a+b) n + nearTable a b n 0 ≤ exp b * expTerm a n := by
  have v := diag_covers (nearTable a b) (nearTable_nonneg h o) n
  rw [nearTable_diag h] at v
  refine h.cost (le_of_not_gt fun e => p.ne' (nearTable_left h e)) v ?_
  intro e
  subst n
  rw [nearTable,tripleMove,small_shift_left h.hi (by decide),shift,
    charge_zero (i := 3) (by norm_num; exact h.lo),expTerm_zero]
  linarith [h.pos,h.flip.pos]

theorem nearTable_budget_right (h : ComparableRates a b) (o : b ≤ a)
    (p : 0 < nearTable a b 0 n) :
    2 * expTerm (a+b) n + nearTable a b 0 n ≤ exp a * expTerm b n := by
  have v := diag_covers (fun i j => nearTable a b j i) (fun _ _ => nearTable_nonneg h o _ _) n
  rw [diag_flip,nearTable_diag h,add_comm a b] at v
  rw [add_comm a b]
  refine h.flip.cost (le_of_not_gt fun e => p.ne' (nearTable_right h e)) v ?_
  intro e
  subst n
  rw [nearTable,tripleMove,small_shift_left h.lo (by decide),shift,
    charge_zero (i := 3) (by norm_num; exact h.hi),expTerm_zero]
  linarith

def threePlan (h : ComparableRates a b) (o : b ≤ a) : BudgetPlan a b 1 where
  t := nearTable a b
  nonneg := nearTable_nonneg h o
  left ha hb := ⟨expTerm_pos (add_pos ha hb),fun _ => mul_pos (exp_pos _) (expTerm_pos ha _),
    nearTable_nonneg h o, nearTable_row h, nearTable_diag h, fun _ p => nearTable_budget_left h o p⟩
  right ha hb := ⟨expTerm_pos (add_pos ha hb),fun _ => mul_pos (exp_pos _) (expTerm_pos hb _),
    fun _ _ => nearTable_nonneg h o _ _, nearTable_col h,
    fun n => (diag_flip _ n).trans (nearTable_diag h n),fun _ p => nearTable_budget_right h o p⟩
  intact n hn := by
    rw [nearTable,small_shift_left h.lo hn,small_shift_left h.hi (by decide)]
    interval_cases n <;> norm_num [tripleMove,expTerm,Nat.factorial]
  strict := by
    have p := h.pos
    have q := h.flip.pos
    rw [nearTable,small_shift_left h.hi (by decide),shift,
      charge_zero (i := 1+1+1) (by norm_num; exact h.lo),
      charge_zero (i := 1+1) (by norm_num; linarith [h.lo])]
    norm_num [tripleMove,expTerm,Nat.factorial]
    nlinarith

end FinitePoissonSplitting
