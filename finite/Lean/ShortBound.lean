module

public import ShortTilt

@[expose] public section

/-! # Nonnegativity of the short-side corrections -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Completion


variable {a b : ℝ} {i : ℕ}

lemma limited_bound (ha : 100 ≤ a) (hb : 0 < b) (hab : b ≤ a) (h : max b 9 < (i:ℝ)) :
    limited b i ≤ a/2 * expTerm b i := by
  rw [limited,ite_eq_left h]
  have g : 2*√b+1 ≤ a/2 := by
    nlinarith [Real.sq_sqrt hb.le,sq_nonneg (√b-4)]
  exact (expTail_bound hb (le_trans (le_max_left ..) h.le)).trans
    (mul_le_mul_of_nonneg_right g (expTerm_pos hb i).le)

lemma limited_down (hb : 0 < b) (h : b < ((i+1:ℕ):ℝ)) :
    expTerm b (i+1) ≤ expTerm b i := by
  push_cast at h
  nlinarith [expTerm_succ b i,expTerm_pos hb (i+1)]

lemma short_nonneg (ha : 100 ≤ a) (hb : 0 < b) (hab : b ≤ a) (i j : ℕ) :
    0 ≤ expTerm b i * expTerm a j + short b i j := by
  have ep := expTerm_pos hb i
  have pa : 0 < a := by linarith
  match j with
  | 0 =>
    by_cases hi : max b 9 < (i:ℝ)
    · rw [expTerm_zero,mul_one,short_axis hi,add_neg_cancel]
    rw [short,transfer,stepTwo,change,expTerm_zero,
      show limited b i = 0 from ite_eq_right hi]
    linarith [limited_positive hb.le (i+1)]
  | 1 =>
    rw [short_one,expTerm_one]
    have h : limited b (i+2) ≤ expTerm b i * a := by
      by_cases hi : max b 9 < ((i+2:ℕ):ℝ)
      · have e := limited_bound ha hb hab hi
        have p : b < ((i+2:ℕ):ℝ) := lt_of_le_of_lt (le_max_left ..) hi
        have f := limited_down (i := i+1) hb p
        have q : expTerm b (i+1) ≤ 2*expTerm b i := by
          push_cast at p
          have w : b ≤ 2*((i:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) i]
          apply (mul_le_mul_iff_right₀ (by positivity : 0 < (i:ℝ)+1)).mp
          rw [expTerm_succ]
          nlinarith
        linarith [mul_le_mul_of_nonneg_left (f.trans q) pa.le]
      rw [show limited b (i+2) = 0 from ite_eq_right hi]
      positivity
    linarith [limited_positive hb.le i]

  | 2 =>
    rw [short_two]
    have h : limited b (i+1) ≤ expTerm b i * expTerm a 2 := by
      by_cases hi : max b 9 < ((i+1:ℕ):ℝ)
      · have e := limited_bound ha hb hab hi
        have f := limited_down hb (lt_of_le_of_lt (le_max_left ..) hi)
        have k : a/2 ≤ expTerm a 2 := by
          norm_num [expTerm,Nat.factorial]
          nlinarith
        rw [mul_comm (expTerm b i)]
        exact e.trans (mul_le_mul k f (expTerm_pos hb _).le (expTerm_pos pa _).le)
      rw [show limited b (i+1) = 0 from ite_eq_right hi]
      exact mul_nonneg ep.le (expTerm_pos pa _).le
    linarith [limited_positive hb.le (i+2)]
  | j+3 =>
    rw [short_right b i (by omega),add_zero]
    exact mul_nonneg ep.le (expTerm_pos pa _).le

lemma triple_nonneg (ha : 100 ≤ a) (hb : 1 ≤ b) (hab : b ≤ a) (i j : ℕ) :
    0 ≤ expTerm a i * expTerm b j + tripleMove b i j := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have f : 6*b ≤ a*b^3 := by
    have d := pow_le_pow_left₀ (show 0 ≤ (1:ℝ) by norm_num) hb 2
    nlinarith [mul_le_mul_of_nonneg_right (show 6 ≤ a*b^2 by nlinarith) pb.le]
  have g : 6*b ≤ a^3 := by nlinarith [mul_nonneg pa.le (show 0 ≤ a^2-6 by nlinarith)]
  unfold tripleMove
  split
  all_goals first
    | exact add_nonneg (mul_nonneg (expTerm_pos pa _).le (expTerm_pos pb _).le) (by positivity)
    | norm_num [expTerm,Nat.factorial]
  all_goals linarith

end Completion
end FinitePoissonSplitting
