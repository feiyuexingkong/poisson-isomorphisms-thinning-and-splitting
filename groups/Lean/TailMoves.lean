module

public import ExpTail
public import EndpointGap
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Six-cell tail moves summed explicitly

A row contains only differences of three successive tail amounts.
The formula conserves row, column and antidiagonal totals.
-/

open Real FinitePoissonSplitting
noncomputable section
namespace PoissonGroups

abbrev Table := ℕ → ℕ → ℝ
def diag (T : Table) (n : ℕ) := ∑ i ∈ Finset.range (n+1), T i (n-i)

lemma diag_flip (T : Table) (n : ℕ) : diag (fun i j => T j i) n = diag T n := by
  unfold diag
  rw [← Finset.sum_range_reflect (fun i => T i (n-i)) (n+1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [Nat.add_sub_cancel, show n - (n-i) = i from by omega]

lemma diag_add (T U : Table) (n : ℕ) :
    diag (fun i j => T i j + U i j) n = diag T n + diag U n := by
  simp only [diag,Finset.sum_add_distrib]

def charge (c : ℝ) (i : ℕ) := if c < (i:ℝ) then expTail c i else 0

def shift (c : ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => charge c (i+1) - charge c i
  | 1 => charge c i - charge c (i+2)
  | 2 => charge c (i+2) - charge c (i+1)
  | _ + 3 => 0

variable {c d : ℝ}

lemma charge_zero {i : ℕ} (hi : (i:ℝ) ≤ c) : charge c i = 0 :=
  ite_eq_right (not_lt.mpr hi)

lemma charge_nonneg (hc : 0 ≤ c) (i : ℕ) : 0 ≤ charge c i := by
  unfold charge
  split
  · exact expTail_nonneg hc _
  · exact le_rfl

lemma charge_bound (hc : 0 < c) (i : ℕ) :
    charge c i ≤ (2 * √c + 1) * expTerm c i := by
  unfold charge
  split
  · next h => exact expTail_bound hc h.le
  · exact mul_nonneg (by positivity) (expTerm_pos hc i).le

lemma charge_summable (hc : 0 < c) : Summable (charge c) :=
  Summable.of_nonneg_of_le (charge_nonneg hc.le) (charge_bound hc)
    ((expTerm_summable c).mul_left _)

lemma shift_left (hc : 9 ≤ c) {i : ℕ} (hi : i ≤ 7) (j : ℕ) :
    shift c i j = 0 := by
  have hi' : (i:ℝ) ≤ 7 := by exact_mod_cast hi
  have a := charge_zero (c := c) (i := i) (by linarith)
  have b := charge_zero (c := c) (i := i+1) (by push_cast; linarith)
  have e := charge_zero (c := c) (i := i+2) (by push_cast; linarith)
  match j with
  | 0 | 1 | 2 | _ + 3 => simp [shift,a,b,e]

lemma shift_right (c : ℝ) (i : ℕ) {j : ℕ} (hj : 3 ≤ j) : shift c i j = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm]
  rfl

lemma shift_axis {i : ℕ} (hi : c < i) : shift c i 0 = - expTerm c i := by
  have hs : c < ((i+1:ℕ):ℝ) := by push_cast; linarith
  rw [shift, charge, charge,ite_eq_left hi,ite_eq_left hs,expTail_step c i]
  ring

lemma shift_row (c : ℝ) (i : ℕ) : HasSum (shift c i) 0 := by
  have h : HasSum (shift c i) (∑ j ∈ Finset.range 3, shift c i j) :=
    hasSum_sum_of_ne_finset_zero (fun _ hj => shift_right _ _ (not_lt.mp
      (mt Finset.mem_range.mpr hj)))
  have eq : (∑ j ∈ Finset.range 3, shift c i j) = 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,zero_add,shift]
    ring
  rwa [eq] at h

lemma shift_col (hc : 9 ≤ c) (j : ℕ) : HasSum (fun i => shift c i j) 0 := by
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

lemma shift_diag (hc : 9 ≤ c) (n : ℕ) : diag (shift c) n = 0 := by
  rw [← diag_flip,diag]
  match n with
  | 0 =>
    simpa using shift_left hc (i := 0) (by decide) 0
  | 1 =>
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    rw [shift_left hc (i := 1-0) (by decide),shift_left hc (i := 1-1) (by decide),add_zero]
  | n + 2 =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : (∑ i ∈ Finset.range n, shift c (n+2-(i+3)) (i+3)) = 0 :=
      Finset.sum_eq_zero fun _ _ => rfl
    rw [hz]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, show n+2-1=n+1 by omega, shift]
    ring

lemma Scale.sqrt_bound (h : Scale c d) :
    2 * √c + 1 ≤ 7/9 * d := by
  have lt : 3 * √c ≤ d := by
    nlinarith [Real.sq_sqrt h.cpos.le,h.gap,h.dmin]
  linarith [h.dmin]

lemma Scale.cover_two (h : Scale c d) (i : ℕ) :
    charge c (i+1) ≤ expTerm c i * expTerm d 2 := by
  have hc := h.cpos
  have hd := h.dpos
  have ep := expTerm_pos hc i
  have eq : expTerm d 2 = d^2/2 := by norm_num [expTerm, Nat.factorial]
  by_cases hi : ((i+1:ℕ):ℝ) ≤ c
  · rw [charge_zero hi]
    exact mul_nonneg ep.le (expTerm_pos hd _).le
  have le : expTerm c (i+1) ≤ expTerm c i := by
    push_cast at hi
    nlinarith [expTerm_succ c i,expTerm_pos hc (i+1)]
  have ls : 2 * √c + 1 ≤ expTerm d 2 := by
    rw [eq]
    nlinarith [h.sqrt_bound,h.dmin]
  refine (charge_bound hc _).trans ?_
  rw [mul_comm (expTerm c i)]
  exact mul_le_mul ls le (expTerm_pos hc _).le (expTerm_pos hd _).le

lemma Scale.cover_one (h : Scale c d) (i : ℕ) :
    charge c (i+2) ≤ expTerm c i * expTerm d 1 := by
  have hc := h.cpos
  have hd := h.dpos
  have ep := expTerm_pos hc i
  rw [expTerm_one]
  by_cases hi : ((i+2:ℕ):ℝ) ≤ c
  · rw [charge_zero hi]
    exact mul_nonneg ep.le hd.le
  push_cast at hi
  have h1 : 8/9 * c ≤ i+1 := by linarith [h.cmin]
  have e1 := expTerm_succ c i
  have e2 := expTerm_succ c (i+1)
  push_cast at e2
  have le : expTerm c (i+2) ≤ expTerm c (i+1) := by
    nlinarith [expTerm_pos hc (i+2)]
  have le' : 7/9 * expTerm c (i+2) ≤ expTerm c i := by
    apply (mul_le_mul_iff_right₀ hc).mp
    nlinarith [expTerm_pos hc (i+1)]
  refine (charge_bound hc _).trans ?_
  calc
    _ ≤ 7/9*d * expTerm c (i+2) :=
      mul_le_mul_of_nonneg_right h.sqrt_bound (expTerm_pos hc _).le
    _ = 7/9 * expTerm c (i+2) * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right le' hd.le

theorem Scale.shift_nonneg (h : Scale c d) (i j : ℕ) :
    0 ≤ expTerm c i * expTerm d j + shift c i j := by
  have ep := expTerm_pos h.cpos i
  match j with
  | 0 =>
    by_cases hi : c < i
    · rw [expTerm_zero,mul_one,shift_axis hi,add_neg_cancel]
    rw [shift,charge_zero (le_of_not_gt hi),sub_zero,expTerm_zero,mul_one]
    exact add_nonneg ep.le (charge_nonneg h.cpos.le _)
  | 1 =>
    rw [shift]
    linarith [charge_nonneg h.cpos.le i,h.cover_one i]
  | 2 =>
    rw [shift]
    linarith [charge_nonneg h.cpos.le (i+2),h.cover_two i]
  | j+3 =>
    rw [shift,add_zero]
    exact mul_nonneg ep.le (expTerm_pos h.dpos _).le

end PoissonGroups
