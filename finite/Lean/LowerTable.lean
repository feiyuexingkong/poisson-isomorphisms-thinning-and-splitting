module

public import LowerData

@[expose] public section

/-! # The two-count table on the first interval -/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Lower

def table (a b : ℝ) : Table := fun i j =>
  expTerm a i * expTerm b j + adjust a i j + adjust b j i + move b (delta a b) i j

def entry (a b : ℝ) : Table
  | 0,0 => 1
  | 1,0 => a+b
  | 2,0 => u a b
  | 0,2 => v b
  | 1,1 => spare a b
  | 1,2 => m12 a b
  | 2,1 => m21 a b
  | 1,3 => (a+1)*z b + w b + delta a b/2
  | 3,1 => (b+1)*z a + w a + delta a b/2
  | 1,4 => m14 a b
  | 4,1 => m14 b a
  | 2,3 => m23 a b
  | 3,2 => m23 b a
  | 2,4 => m24 a b
  | 4,2 => m24 b a
  | 3,3 => z a * z b - delta a b
  | 3,4 => z a * w b
  | 4,3 => w a * z b
  | 4,4 => w a * w b
  | _,_ => 0

lemma t3 (a : ℝ) : expTail a 3 = tail3 a := by
  have e : expTail a 0 = exp a := by
    simpa only [expTail,Nat.add_zero] using (expTerm_hasSum a).tsum_eq
  rw [expTail_step a 0,expTail_step a 1,expTail_step a 2,expTerm_zero,expTerm_one,x_eq] at e
  unfold tail3 v
  linarith

lemma t4 (a : ℝ) : expTail a 4 = tail4 a := by
  have e := t3 a
  rw [expTail_step a 3,z_eq] at e
  unfold tail4
  linarith

lemma t5 (a : ℝ) : expTail a 5 = tail4 a - w a := by
  have e := t4 a
  rw [expTail_step a 4,w_eq] at e
  linarith

lemma t6 (a : ℝ) : expTail a 6 = tail4 a - w a - expTerm a 5 := by
  have e := t5 a
  rw [expTail_step a 5] at e
  linarith

lemma adjust0 (a : ℝ) : adjust a 0 0 = 0 ∧ adjust a 0 1 = 0 ∧ adjust a 0 2 = 0 := by
  norm_num [adjust,due]

set_option maxHeartbeats 1800000 in
lemma small (a b : ℝ) {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) :
    table a b i j = entry a b i j := by
  interval_cases i <;> interval_cases j <;>
    norm_num [table,entry,move,adjust,due,t3,t4,t5,t6,x_eq,z_eq,w_eq,
      m12,m21,m14,m23,m24,spare,u,p,delta,tail4,tail3,x] <;> ring

variable {a b : ℝ} {i j : ℕ}

lemma largeL (a b : ℝ) (hi : 4 < i) (j : ℕ) :
    table a b i j = expTerm a i * expTerm b j + adjust a i j := by
  rw [table,adjust_right b j (j := i) (by omega),move_left _ _ hi,add_zero,add_zero]

lemma largeR (a b : ℝ) (i : ℕ) (hj : 4 < j) :
    table a b i j = expTerm b j * expTerm a i + adjust b j i := by
  rw [table,adjust_right a i (j := j) (by omega),move_right _ _ i hj,add_zero,add_zero,mul_comm]

lemma x_lower (ha : 4/3 < a) : 1/2 < x a := by
  unfold x
  nlinarith

lemma high_positive (ha : 4/3 < a) (hb : 0 < b) (ub : b < 2) (hi : 3 ≤ i) :
    0 < x a * expTerm b i - expTerm b (i+1) := by
  have r : (3:ℝ) ≤ i := by exact_mod_cast hi
  have e := expTerm_succ b i
  linarith [mul_lt_mul_of_pos_right ub (expTerm_pos hb i),
    mul_le_mul_of_nonneg_right r (expTerm_pos hb (i+1)).le,
    mul_lt_mul_of_pos_right (x_lower ha) (expTerm_pos hb i)]

lemma m_pos (ha : 4/3 < a) (hb : 0 < b) (ub : b < 2) (hd : 0 < delta a b) :
    0 < m23 a b ∧ 0 < m24 a b := by
  have l := high_positive ha hb ub (le_refl 3)
  have r := high_positive ha hb ub (by decide : 3 ≤ 4)
  rw [z_eq,w_eq] at l
  rw [w_eq] at r
  constructor
  · exact add_pos l (half_pos hd)
  · exact add_pos r (half_pos hd)

lemma large_pos (ha : 4/3 < a) (hb : 0 < b) (ub : b < 2) (hi : 4 < i) (j : ℕ) :
    0 ≤ expTerm b i * expTerm a j + adjust b i j := by
  obtain ⟨x,y,z⟩ := adjust_hi b (show 3 ≤ i by omega)
  have p : 0 < a := by linarith
  match j with
  | 0 => rw [expTerm_zero,mul_one,x,add_neg_cancel]
  | 1 =>
    rw [y]
    exact add_nonneg (mul_nonneg (expTerm_pos hb _).le (expTerm_pos p _).le)
      (add_pos (expTerm_pos hb _) (expTerm_pos hb _)).le
  | 2 =>
    rw [z,x_eq,mul_comm,← sub_eq_add_neg]
    exact (high_positive ha hb ub (by omega : 3 ≤ i)).le
  | _ + 3 =>
    rw [adjust,add_zero]
    exact mul_nonneg (expTerm_pos hb _).le (expTerm_pos p _).le

namespace Range
variable (h : Range a b)
include h

lemma row (i : ℕ) : HasSum (table a b i) (exp b * expTerm a i) := by
  have r := ((((expTerm_hasSum b).mul_left (expTerm a i)).add (adjust_row a i)).add
    (adjust_col h.bpos (by linarith [h.bu]) i)).add (move_row b (delta a b) i)
  rw [add_zero,add_zero,add_zero,mul_comm (expTerm a i)] at r
  exact r

lemma col (j : ℕ) : HasSum (fun i => table a b i j) (exp a * expTerm b j) := by
  have r := ((((expTerm_hasSum a).mul_right (expTerm b j)).add
    (adjust_col h.apos (by linarith [h.au]) j)).add (adjust_row b j)).add
      (move_col b (delta a b) j)
  rw [add_zero,add_zero,add_zero] at r
  exact r

omit h in
lemma diagonal (a b : ℝ) (n : ℕ) : diag (table a b) n = expTerm (a+b) n := by
  unfold table
  rw [diag_add,diag_add,diag_add,diag_flip (adjust b),adjust_diag,adjust_diag,
    move_diag,add_zero,add_zero,add_zero]
  exact expTerm_add a b n

lemma small_nonneg (i j : ℕ) : 0 ≤ entry a b i j := by
  have a₀ := h.apos
  have b₀ := h.bpos
  have z₁ : 0 < z a := by unfold z; positivity
  have z₂ : 0 < z b := by unfold z; positivity
  have w₁ : 0 < w a := by unfold w; positivity
  have w₂ : 0 < w b := by unfold w; positivity
  have e₁ := h.pa
  have e₂ := h.pb
  have e₃ := h.sp
  have e₄ := h.ab
  have e₅ := h.ba
  have e₆ := h.one
  have e₇ := h.four
  have e₈ := h.d
  have e₉ := sub_pos.mpr h.zz
  obtain ⟨s,t⟩ := m_pos h.al h.bpos h.bu h.d
  obtain ⟨u,v⟩ := m_pos h.bl h.apos h.au (by rw [delta_swap]; exact h.d)
  unfold entry
  split <;> positivity

theorem nonneg (i j : ℕ) : 0 ≤ table a b i j := by
  by_cases hi : 4 < i
  · rw [largeL a b hi]
    exact large_pos h.bl h.apos h.au hi j
  by_cases hj : 4 < j
  · rw [largeR a b i hj]
    exact large_pos h.al h.bpos h.bu hj i
  rw [small a b (not_lt.mp hi) (not_lt.mp hj)]
  exact h.small_nonneg _ _

end Range

lemma axes (a b : ℝ) (hn : 3 ≤ i) : table a b i 0 = 0 ∧ table a b 0 i = 0 := by
  by_cases hi : i ≤ 4
  · rw [small a b hi (by decide),small a b (by decide) hi]
    interval_cases i <;> exact ⟨rfl,rfl⟩
  rw [largeL a b (not_le.mp hi),largeR a b _ (not_le.mp hi),expTerm_zero,expTerm_zero,
    (adjust_hi a hn).1,(adjust_hi b hn).1,mul_one,mul_one,add_neg_cancel,add_neg_cancel]
  exact ⟨rfl,rfl⟩

end Lower
end FinitePoissonSplitting
