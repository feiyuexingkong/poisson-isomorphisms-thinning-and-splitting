module

public import ThreeTail

@[expose] public section

/-!
# Moving singletons with the third row

We use h = 3 throughout the whole range. This leaves both tails
untouched after the six-cell move and costs only one triple.
-/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting

variable {a b c d : ℝ}

theorem small_shift_left (hc : 3 ≤ c) {i : ℕ} (hi : i ≤ 1) (j : ℕ) :
    shift c i j = 0 := by
  have hi' : (i:ℝ) ≤ 1 := by exact_mod_cast hi
  have p := charge_zero (c := c) (i := i) (by linarith)
  have q := charge_zero (c := c) (i := i+1) (by push_cast; linarith)
  have r := charge_zero (c := c) (i := i+2) (by push_cast; linarith)
  match j with
  | 0 | 1 | 2 | _ + 3 => simp [shift,p,q,r]

theorem small_shift_col (hc : 2 ≤ c) (j : ℕ) : HasSum (fun i => shift c i j) 0 := by
  have h := charge_summable (show 0 < c by linarith)
  let q := ∑' i, charge c i
  have sub {f : ℕ → ℝ} (hs : HasSum f q) (z : f 0 = 0) :
      HasSum (fun i => f (i+1)) q := by
    have eq := hs.summable.tsum_eq_zero_add
    rw [z,zero_add,hs.tsum_eq] at eq
    rw [eq]
    exact ((summable_nat_add_iff 1).mpr hs.summable).hasSum
  have h1 := sub h.hasSum (charge_zero (by simp; linarith))
  have h2 := sub h1 (charge_zero (by norm_num; linarith))
  match j with
  | 0 => rw [← sub_self q]; exact h1.sub h.hasSum
  | 1 => rw [← sub_self q]; exact h.hasSum.sub h2
  | 2 => rw [← sub_self q]; exact h2.sub h1
  | _ + 3 => exact hasSum_zero

theorem small_shift_diag (hc : 2 ≤ c) (n : ℕ) : diag (shift c) n = 0 := by
  have h0 : charge c 0 = 0 := charge_zero (by norm_num; linarith)
  have h1 : charge c 1 = 0 := charge_zero (by norm_num; linarith)
  have h2 : charge c 2 = 0 := charge_zero (by norm_num; exact hc)
  rw [← diag_flip,diag]
  match n with
  | 0 => simp [shift,h0,h1]
  | 1 => norm_num [Finset.sum_range_succ,shift,h0,h1,h2]
  | n + 2 =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : (∑ i ∈ Finset.range n, shift c (n+2-(i+3)) (i+3)) = 0 :=
      Finset.sum_eq_zero fun _ _ => rfl
    rw [hz]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, show n+2-1=n+1 by omega, shift]
    ring

def tripleMove (b : ℝ) : Table
  | 0,1 => -b
  | 1,3 => -b
  | 3,0 => -b
  | 1,0 => b
  | 0,3 => b
  | 3,1 => b
  | _,_ => 0

theorem triple_left (b : ℝ) {i : ℕ} (h : 3 < i) (j : ℕ) : tripleMove b i j = 0 := by
  unfold tripleMove
  split <;> first | rfl | omega

theorem triple_right (b : ℝ) (i : ℕ) {j : ℕ} (h : 3 < j) : tripleMove b i j = 0 := by
  unfold tripleMove
  split <;> first | rfl | omega

theorem triple_swap (b : ℝ) (i j : ℕ) : tripleMove b i j = -tripleMove b j i := by
  by_cases h : 3 < i
  · rw [triple_left _ h,triple_right _ _ h,neg_zero]
  by_cases v : 3 < j
  · rw [triple_right _ _ v,triple_left _ v,neg_zero]
  push Not at h v
  interval_cases i <;> interval_cases j <;> simp [tripleMove]

theorem triple_row (b : ℝ) (i : ℕ) : HasSum (tripleMove b i) 0 := by
  have h : HasSum (tripleMove b i) (∑ j ∈ Finset.range 4, tripleMove b i j) :=
    hasSum_sum_of_ne_finset_zero (fun _ hj => triple_right _ _ (not_lt.mp
      (mt Finset.mem_range.mpr hj)))
  have e : (∑ j ∈ Finset.range 4, tripleMove b i j) = 0 := by
    by_cases hi : 3 < i
    · exact Finset.sum_eq_zero fun _ _ => triple_left _ hi _
    push Not at hi
    interval_cases i <;> norm_num [Finset.sum_range_succ,tripleMove]
  rwa [e] at h

theorem triple_col (b : ℝ) (j : ℕ) : HasSum (fun i => tripleMove b i j) 0 := by
  have h := (triple_row b j).neg
  rw [neg_zero] at h
  exact h.congr_fun fun i => triple_swap _ _ _

theorem triple_diag (b : ℝ) (n : ℕ) : diag (tripleMove b) n = 0 := by
  have h := diag_flip (tripleMove b) n
  unfold diag at h ⊢
  have e : (∑ i ∈ Finset.range (n+1), tripleMove b (n-i) i) =
      ∑ i ∈ Finset.range (n+1), -tripleMove b i (n-i) :=
    Finset.sum_congr rfl fun _ _ => triple_swap _ _ _
  rw [e,Finset.sum_neg_distrib] at h
  linarith

def nearTable (a b : ℝ) : Table := fun i j =>
  expTerm a i * expTerm b j + shift a i j + shift b j i + tripleMove b i j

theorem nearTable_row (h : ComparableRates a b) (i : ℕ) :
    HasSum (nearTable a b i) (exp b * expTerm a i) := by
  have p := ((((expTerm_hasSum b).mul_left (expTerm a i)).add (shift_row a i)).add
    (small_shift_col (show 2 ≤ b by linarith [h.hi]) i)).add (triple_row b i)
  rw [add_zero,add_zero,add_zero,mul_comm (expTerm a i)] at p
  exact p

theorem nearTable_col (h : ComparableRates a b) (j : ℕ) :
    HasSum (fun i => nearTable a b i j) (exp a * expTerm b j) := by
  have p := ((((expTerm_hasSum a).mul_right (expTerm b j)).add
    (small_shift_col (show 2 ≤ a by linarith [h.lo]) j)).add
    (shift_row b j)).add (triple_col b j)
  rw [add_zero,add_zero,add_zero] at p
  exact p

theorem nearTable_diag (h : ComparableRates a b) (n : ℕ) :
    diag (nearTable a b) n = expTerm (a+b) n := by
  unfold nearTable
  rw [diag_add,diag_add,diag_add,diag_flip (shift b),
      small_shift_diag (show 2 ≤ a by linarith [h.lo]),
      small_shift_diag (show 2 ≤ b by linarith [h.hi]),triple_diag,add_zero,add_zero,add_zero]
  exact expTerm_add a b n

theorem ComparableRates.double_shift (h : ComparableRates a b) (i j : ℕ) :
    0 ≤ expTerm a i * expTerm b j + shift a i j + shift b j i := by
  by_cases hi : 3 ≤ i
  · rw [shift_right b j hi,add_zero]
    exact h.shift_nonneg i j
  by_cases hj : 3 ≤ j
  · rw [shift_right a i hj,add_zero,mul_comm]
    exact h.flip.shift_nonneg j i
  by_cases u : i ≤ 1
  · rw [small_shift_left h.lo u,add_zero,mul_comm]
    exact h.flip.shift_nonneg j i
  by_cases v : j ≤ 1
  · rw [small_shift_left h.hi v,add_zero]
    exact h.shift_nonneg i j
  have si : i = 2 := by omega
  have sj : j = 2 := by omega
  subst i j
  apply add_nonneg (h.shift_nonneg _ _)
  rw [shift,charge_zero (c := b) (i := 2+1) (by norm_num; exact h.hi),sub_zero]
  exact charge_nonneg h.flip.pos.le _

theorem triple_cost (hb : 3 ≤ b) (o : b ≤ a) :
    charge b 5 + b ≤ a * expTerm b 3 := by
  have p : 0 < b := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right o (expTerm_pos p 3).le)
  norm_num [expTerm,Nat.factorial]
  by_cases u : 5 ≤ b
  · rw [charge_zero (i := 5) (by norm_num; exact u)]
    have d := pow_le_pow_left₀ (show (0:ℝ) ≤ 3 by norm_num) hb 3
    nlinarith [mul_le_mul_of_nonneg_left d p.le]
  have f : 36 ≤ b^3*(6-b) := by
    by_cases v : b ≤ 4
    · have f := mul_le_mul (pow_le_pow_left₀ (show (0:ℝ) ≤ 3 by norm_num) hb 3)
        (show 2 ≤ 6-b by linarith) (by norm_num) (by positivity)
      linarith
    · have f := mul_le_mul (pow_le_pow_left₀ (show (0:ℝ) ≤ 4 by norm_num) (not_le.mp v).le 3)
        (show 1 ≤ 6-b by linarith) (by norm_num) (by positivity)
      linarith
  have g := charge_five hb
  norm_num [expTerm,Nat.factorial] at g
  linarith [mul_le_mul_of_nonneg_left f p.le]

theorem nearTable_nonneg (h : ComparableRates a b) (o : b ≤ a) (i j : ℕ) :
    0 ≤ nearTable a b i j := by
  have p := h.pos
  have q := h.flip.pos
  unfold nearTable tripleMove
  split
  · rw [small_shift_left h.lo (by decide), small_shift_left h.hi (by decide),
      expTerm_zero,expTerm_one]
    linarith
  · rw [small_shift_left h.lo (by decide),shift,expTerm_one,
      charge_zero (i := 3) (c := b) (by norm_num; exact h.hi)]
    linarith [triple_cost h.hi o]
  · rw [small_shift_left h.hi (by decide),shift,expTerm_zero,
      charge_zero (i := 3) (c := a) (by norm_num; exact h.lo)]
    have d := pow_le_pow_left₀ (show (0:ℝ) ≤ 3 by norm_num) h.lo 2
    norm_num [expTerm,Nat.factorial]
    linarith [mul_le_mul_of_nonneg_left d p.le,charge_nonneg p.le 4]
  all_goals exact add_nonneg (h.double_shift _ _) (by positivity)

end FinitePoissonSplitting
