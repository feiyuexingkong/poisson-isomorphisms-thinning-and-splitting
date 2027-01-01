module

public import LowerTable
public import UpperPlan

@[expose] public section

/-!
# The upper construction with unequal intensities

Here a is the smaller rate. A fixed tail cutoff removes the
discontinuity at rate three. The finite corner depends only on b.
-/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Tilt
open Lower

def s (b : ℝ) := z b + 19/4*w b - v b

def table (a b : ℝ) : Table := fun i j =>
  expTerm a i * expTerm b j + adjust a i j + adjust b j i +
    Upper.corner b (v b-b) (u b b) (s b) i j

def P (a b : ℝ) := expTerm (a+b)
def Q (a b : ℝ) := exp a * z b

structure OpenData (a b : ℝ) : Prop where
  al : 2 < a
  bl : 2 < b
  au : a < 4
  bu : b < 4
  up : 0 < u a b
  vp : 0 < v b
  um : u a b < P a b 2
  vm : v b < P a b 3
  cells : ∀ i j : Fin 3, 0 < table a b (i.val+1) (j.val+1)
  pair : P a b 2 - u a b < table a b 2 2
  triple : P a b 3 < 8/3 * (Q a b - v b)
  four : P a b 2 + 8/3 * table a b 1 3 < P a b 4
  five : 8/3 * table a b 2 3 < P a b 5
  six : 8/3 * (expTerm a 3 * expTerm b 3) < P a b 6

structure Range (a b : ℝ) : Prop extends OpenData a b where
  order : a ≤ b
  eligible : P a b 3 ≤ Q a b

variable {a b c : ℝ} {i j n : ℕ}

lemma axes (a b : ℝ) : table a b 0 0 = 1 ∧ table a b 1 0 = a+b ∧ table a b 0 1 = 0 ∧
    table a b 2 0 = u a b ∧ table a b 0 2 = 0 ∧ table a b 3 0 = 0 ∧
    table a b 0 3 = v b := by
  norm_num [table,adjust,due,t3,t4,Upper.corner,u,tail3,tail4,x_eq,z_eq]
  ring

lemma far_left (a b : ℝ) (hi : 3 < i) (j : ℕ) :
    table a b i j = expTerm a i * expTerm b j + adjust a i j := by
  rw [table,adjust_right b j (j := i) (by omega),Upper.corner_left _ _ _ _ hi,add_zero,add_zero]

lemma far_right (a b : ℝ) (i : ℕ) (hj : 3 < j) :
    table a b i j = expTerm b j * expTerm a i + adjust b j i := by
  rw [table,adjust_right a i (j := j) (by omega),Upper.corner_right _ _ _ _ i hj,add_zero,add_zero,mul_comm]

lemma high_axes (a b : ℝ) (hn : 4 ≤ n) :
    table a b n 0 = 0 ∧ table a b 0 n = 0 := by
  rw [far_left a b hn,far_right a b _ hn,expTerm_zero,expTerm_zero,
    (adjust_hi a (by omega : 3 ≤ n)).1,(adjust_hi b (by omega : 3 ≤ n)).1,
    mul_one,mul_one,add_neg_cancel,add_neg_cancel]
  exact ⟨rfl,rfl⟩

lemma diagonal (a b : ℝ) (n : ℕ) : diag (table a b) n = P a b n := by
  unfold table
  rw [diag_add,diag_add,diag_add,diag_flip (adjust b),adjust_diag,adjust_diag,
    Upper.corner_diag,add_zero,add_zero,add_zero]
  exact expTerm_add a b n

lemma large_pos (ha : 2 < a) (hb : 0 < b) (ub : b < 4) (hi : 3 < i) (j : ℕ) :
    0 ≤ expTerm b i * expTerm a j + adjust b i j := by
  obtain ⟨s,t,d⟩ := adjust_hi b (show 3 ≤ i by omega)
  have p : 0 < a := by linarith
  match j with
  | 0 => rw [expTerm_zero,mul_one,s,add_neg_cancel]
  | 1 =>
    rw [t]
    exact add_nonneg (mul_nonneg (expTerm_pos hb _).le (expTerm_pos p _).le)
      (add_pos (expTerm_pos hb _) (expTerm_pos hb _)).le
  | 2 =>
    rw [d,x_eq,mul_comm,← sub_eq_add_neg]
    have r : (3:ℝ) < i := by exact_mod_cast hi
    have m : 1 < x a := by unfold x; nlinarith
    linarith [expTerm_succ b i,mul_lt_mul_of_pos_right ub (expTerm_pos hb i),
      mul_lt_mul_of_pos_right r (expTerm_pos hb (i+1)),
      mul_lt_mul_of_pos_right m (expTerm_pos hb i)]
  | _ + 3 =>
    rw [adjust,add_zero]
    exact mul_nonneg (expTerm_pos hb _).le (expTerm_pos p _).le

lemma axes_left (a b : ℝ) (i : ℕ) : table a b i 0 =
    if i = 0 then 1 else if i = 1 then a+b else if i = 2 then u a b else 0 := by
  obtain ⟨h₀,h₁,_,h₂,_,h₃,_⟩ := axes a b
  by_cases hi : 3 < i
  · rw [(high_axes a b hi).1,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  push Not at hi
  interval_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

lemma axes_right (a b : ℝ) (j : ℕ) : table a b 0 j =
    if j = 0 then 1 else if j = 3 then v b else 0 := by
  obtain ⟨h₀,_,h₁,_,h₂,_,h₃⟩ := axes a b
  by_cases hj : 3 < j
  · rw [(high_axes a b hj).2,ite_eq_right (by omega),ite_eq_right (by omega)]
  push Not at hj
  interval_cases j
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

namespace Range
variable (h : Range a b)
include h

lemma apos : 0 < a := by linarith [h.al]
lemma bpos : 0 < b := by linarith [h.bl]
lemma ppos (n : ℕ) : 0 < P a b n := expTerm_pos (add_pos h.apos h.bpos) _

lemma row (i : ℕ) : HasSum (table a b i) (exp b * expTerm a i) := by
  have r := ((((expTerm_hasSum b).mul_left (expTerm a i)).add (adjust_row a i)).add
    (adjust_col h.bpos h.bu i)).add (Upper.corner_row b (v b-b) (u b b) (s b) i)
  rw [add_zero,add_zero,add_zero,mul_comm (expTerm a i)] at r
  exact r

lemma col (j : ℕ) : HasSum (fun i => table a b i j) (exp a * expTerm b j) := by
  have r := ((((expTerm_hasSum a).mul_right (expTerm b j)).add
    (adjust_col h.apos h.au j)).add (adjust_row b j)).add
      (Upper.corner_col b (v b-b) (u b b) (s b) j)
  rw [add_zero,add_zero,add_zero] at r
  exact r

theorem nonneg (i j : ℕ) : 0 ≤ table a b i j := by
  by_cases hi : 3 < i
  · rw [far_left a b hi]
    exact large_pos h.bl h.apos h.au hi j
  by_cases hj : 3 < j
  · rw [far_right a b i hj]
    exact large_pos h.al h.bpos h.bu hj i
  have v₁ := h.up
  have v₂ := h.vp
  have v₃ := add_pos h.apos h.bpos
  match i,j with
  | 0,j => rw [axes_right]; split <;> positivity
  | i,0 => rw [axes_left]; split <;> positivity
  | i+1,j+1 => exact (h.cells ⟨i,by omega⟩ ⟨j,by omega⟩).le

end Range
end Tilt
end FinitePoissonSplitting
