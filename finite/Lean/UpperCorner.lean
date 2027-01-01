module

public import UpperAlgebra
public import ThreeMoves

@[expose] public section

/-!
# An explicit table on the full upper diagonal interval

Changing the corner of the twice-shifted independent table leaves
all three projections unchanged. Only the axes 1, 2 on the left
and 3 on the right have positive masses away from the origin.
-/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Upper

def corner (c t u s : ℝ) : Table
  | 0,1 => -c
  | 0,2 => -t
  | 0,3 => c+t
  | 1,0 => c
  | 1,1 => 2*t-u
  | 1,2 => s+u-t
  | 1,3 => -s-c-t
  | 2,0 => u-t
  | 2,1 => -s-t
  | 2,2 => 2*t-u
  | 2,3 => s
  | 3,0 => t-u-c
  | 3,1 => s+u+c-t
  | 3,2 => -s
  | _,_ => 0

variable (c t u₀ s : ℝ)

lemma corner_left {i : ℕ} (hi : 3 < i) (j : ℕ) : corner c t u₀ s i j = 0 := by
  unfold corner
  split <;> first | rfl | omega

lemma corner_right (i : ℕ) {j : ℕ} (hj : 3 < j) : corner c t u₀ s i j = 0 := by
  unfold corner
  split <;> first | rfl | omega

lemma corner_row (i : ℕ) : HasSum (corner c t u₀ s i) 0 := by
  have h : HasSum (corner c t u₀ s i) (∑ j ∈ Finset.range 4, corner c t u₀ s i j) :=
    hasSum_sum_of_ne_finset_zero (fun _ hj => corner_right _ _ _ _ _ (not_lt.mp
      (mt Finset.mem_range.mpr hj)))
  have q : (∑ j ∈ Finset.range 4, corner c t u₀ s i j) = 0 := by
    by_cases l : 3 < i
    · exact Finset.sum_eq_zero fun _ _ => corner_left _ _ _ _ l _
    push Not at l
    interval_cases i <;> norm_num [Finset.sum_range_succ,corner] <;> ring
  rwa [q] at h

lemma corner_col (j : ℕ) : HasSum (fun i => corner c t u₀ s i j) 0 := by
  have h : HasSum (fun i => corner c t u₀ s i j) (∑ i ∈ Finset.range 4, corner c t u₀ s i j) :=
    hasSum_sum_of_ne_finset_zero (fun _ hi => corner_left _ _ _ _ (not_lt.mp
      (mt Finset.mem_range.mpr hi)) _)
  have q : (∑ i ∈ Finset.range 4, corner c t u₀ s i j) = 0 := by
    by_cases l : 3 < j
    · exact Finset.sum_eq_zero fun _ _ => corner_right _ _ _ _ _ l
    push Not at l
    interval_cases j <;> norm_num [Finset.sum_range_succ,corner] <;> ring
  rwa [q] at h

lemma corner_diag (n : ℕ) : diag (corner c t u₀ s) n = 0 := by
  by_cases l : 6 < n
  · apply Finset.sum_eq_zero
    intro i hi
    by_cases k : 3 < i
    · exact corner_left _ _ _ _ k _
    exact corner_right _ _ _ _ _ (by omega)
  push Not at l
  interval_cases n <;> norm_num [diag,Finset.sum_range_succ,corner] <;> ring

def table (c : ℝ) : Table := fun i j =>
  expTerm c i * expTerm c j + shift c i j + shift c j i +
    corner c (x c + charge c 3) (u c) (z c + 19/4*w c - v c) i j

def lowEntry (c : ℝ) : Table
  | 0,0 => 1
  | 0,3 => v c
  | 1,0 => 2*c
  | 1,1 => alpha c
  | 1,2 => q12 c
  | 1,3 => q13 c
  | 2,0 => u c
  | 2,1 => q21 c
  | 2,2 => q22 c
  | 2,3 => q23 c
  | 3,1 => q31 c
  | 3,2 => q32 c
  | 3,3 => z c ^ 2
  | _,_ => 0

variable {c : ℝ}

lemma Range.row (h : Range c) (i : ℕ) : HasSum (table c i) (exp c * expTerm c i) := by
  have q := ((((expTerm_hasSum c).mul_left (expTerm c i)).add (shift_row c i)).add
    (small_shift_col h.two i)).add
    (corner_row c (x c+charge c 3) (u c) (z c+19/4*w c-v c) i)
  rw [add_zero,add_zero,add_zero,mul_comm (expTerm c i)] at q
  exact q

lemma Range.col (h : Range c) (j : ℕ) :
    HasSum (fun i => table c i j) (exp c * expTerm c j) := by
  have q := ((((expTerm_hasSum c).mul_right (expTerm c j)).add (small_shift_col h.two j)).add
    (shift_row c j)).add (corner_col c (x c+charge c 3) (u c) (z c+19/4*w c-v c) j)
  rw [add_zero,add_zero,add_zero] at q
  exact q

lemma Range.diagonal (h : Range c) (n : ℕ) : diag (table c) n = expTerm (c+c) n := by
  unfold table
  rw [diag_add,diag_add,diag_add,diag_flip (shift c),small_shift_diag h.two,
    corner_diag,add_zero,add_zero,add_zero]
  exact expTerm_add c c n

lemma Range.tail_four (h : Range c) : charge c 4 = v c - c - x c - z c := by
  have w : expTail c 0 = exp c := by
    simpa only [expTail,Nat.add_zero] using (expTerm_hasSum c).tsum_eq
  rw [expTail_step c 0,expTail_step c 1,expTail_step c 2,expTail_step c 3] at w
  rw [charge,ite_eq_left (show c < ((4:ℕ):ℝ) by norm_num; linarith [h.high])]
  norm_num [expTerm,Nat.factorial] at w
  unfold x z v
  linarith

lemma Range.tail_five (h : Range c) : charge c 5 = v c - c - x c - z c - w c := by
  have p := h.tail_four
  rw [charge,ite_eq_left (show c < ((4:ℕ):ℝ) by norm_num; linarith [h.high]),
    expTail_step c 4] at p
  rw [charge,ite_eq_left (show c < ((5:ℕ):ℝ) by norm_num; linarith [h.high])]
  norm_num [expTerm,Nat.factorial] at p
  unfold w
  linarith

set_option maxHeartbeats 1000000 in
theorem Range.corner_formula (h : Range c) {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3) :
    table c i j = lowEntry c i j := by
  have h0 : charge c 0 = 0 := charge_zero (by norm_num; linarith [h.two])
  have h1 : charge c 1 = 0 := charge_zero (by norm_num; linarith [h.two])
  have h2 : charge c 2 = 0 := charge_zero (by norm_num; exact h.two)
  interval_cases i <;> interval_cases j <;>
    norm_num [table,shift,corner,lowEntry,h0,h1,h2,h.tail_four,h.tail_five,
      alpha,beta,q12,q13,q21,q22,q23,q31,q32,u,x,z,w,expTerm,Nat.factorial] <;> ring

lemma Range.low_nonneg (h : Range c) (i j : ℕ) : 0 ≤ lowEntry c i j := by
  have p := h.pos
  have r := h.w_pos
  have a := h.alpha_pos
  have b := h.u_pos
  have d : 0 ≤ v c := by unfold v; linarith [h.y]
  have a₁ := h.q12_pos
  have a₂ := h.q21_pos
  have a₃ := a.trans_le h.q22_space
  have a₄ := h.q23_pos
  have a₅ := h.q31_pos
  have a₆ := h.q32_pos
  unfold lowEntry
  split <;> first | positivity | (unfold q13; positivity)

lemma Range.far_left (_h : Range c) {i : ℕ} (hi : 3 < i) (j : ℕ) :
    table c i j = expTerm c i * expTerm c j + shift c i j := by
  rw [table,shift_right c j (j := i) (by omega),corner_left _ _ _ _ hi,add_zero,add_zero]

lemma Range.far_right (_h : Range c) (i : ℕ) {j : ℕ} (hj : 3 < j) :
    table c i j = expTerm c j * expTerm c i + shift c j i := by
  rw [table,shift_right _ _ (by omega),corner_right _ _ _ _ _ hj,add_zero,add_zero,mul_comm]

lemma Range.far_charge (h : Range c) {n : ℕ} (hn : 3 < n) :
    charge c n ≤ (n-1:ℝ) * expTerm c n := by
  have p : (4:ℝ) ≤ n := by exact_mod_cast hn
  have l : c < (n:ℝ) := by linarith [h.high]
  rw [charge,ite_eq_left l]
  exact (tail_three h.pos.le l.le).trans (mul_le_mul_of_nonneg_right
    ((tailFactor_bound p).trans (by linarith)) (expTerm_pos h.pos _).le)

lemma Range.far_nonneg (h : Range c) {i : ℕ} (hi : 3 < i) (j : ℕ) :
    0 ≤ expTerm c i * expTerm c j + shift c i j := by
  have p : (3:ℝ) < i := by exact_mod_cast hi
  have l : c < (i:ℝ) := by linarith [h.high]
  match j with
  | 0 => rw [expTerm_zero,mul_one,shift_axis l,add_neg_cancel]
  | 1 =>
    have r := h.far_charge (n := i+2) (by omega)
    have t := expTerm_succ c (i+1)
    push_cast at t r
    have e : expTerm c (i+2) ≤ expTerm c (i+1) := by
      apply le_of_mul_le_mul_left _ h.pos
      rw [← t]
      exact mul_le_mul_of_nonneg_right (by linarith) (expTerm_pos h.pos _).le
    rw [shift,expTerm_one]
    linarith [charge_nonneg h.pos.le i,expTerm_succ c i,
      mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (i:ℝ)+1)]
  | 2 =>
    have r := h.far_charge (n := i+1) (by omega)
    push_cast at r
    have e : c ≤ expTerm c 2 := by
      simpa [x,expTerm,Nat.factorial] using h.x_lower
    rw [shift]
    linarith [charge_nonneg h.pos.le (i+2),expTerm_succ c i,expTerm_pos h.pos (i+1),
      mul_le_mul_of_nonneg_right e (expTerm_pos h.pos i).le]
  | j+3 =>
    rw [shift,add_zero]
    exact mul_nonneg (expTerm_pos h.pos _).le (expTerm_pos h.pos _).le

theorem Range.nonneg (h : Range c) (i j : ℕ) : 0 ≤ table c i j := by
  by_cases hi : 3 < i
  · rw [h.far_left hi]
    exact h.far_nonneg hi j
  by_cases hj : 3 < j
  · rw [h.far_right _ hj]
    exact h.far_nonneg hj i
  rw [h.corner_formula (not_lt.mp hi) (not_lt.mp hj)]
  exact h.low_nonneg _ _

end Upper
end FinitePoissonSplitting
