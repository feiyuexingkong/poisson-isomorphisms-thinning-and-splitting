module

public import TiltTable

@[expose] public section

/-!
# Capacities for one pair test and a column of triple tests
-/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Tilt

open Lower

def testA (a b : ℝ) (n : ℕ) := if n = 4 then P a b 2 else 0
def testB (a b : ℝ) (n : ℕ) :=
  if 4 ≤ n then table a b (n-3) 3 * (P a b 3 / (Q a b - v b)) else 0

variable {a b : ℝ}

lemma Range.pair_ratio (h : Range a b) : 0 < u a b / P a b 2 ∧ u a b / P a b 2 < 1 :=
  ⟨div_pos h.up (h.ppos _),(div_lt_one (h.ppos _)).mpr h.um⟩

lemma Range.triple_ratio (h : Range a b) : 0 < v b / P a b 3 ∧ v b / P a b 3 < 1 :=
  ⟨div_pos h.vp (h.ppos _),(div_lt_one (h.ppos _)).mpr h.vm⟩

lemma Range.divisor (h : Range a b) : 0 < Q a b - v b := by
  linarith [h.triple,h.ppos 3]

lemma Range.testA_nonneg (h : Range a b) (n : ℕ) : 0 ≤ testA a b n := by
  unfold testA
  split
  · exact (h.ppos 2).le
  · exact le_rfl

lemma Range.testB_nonneg (h : Range a b) (n : ℕ) : 0 ≤ testB a b n := by
  unfold testB
  split
  · exact mul_nonneg (h.nonneg _ _) (div_pos (h.ppos _) h.divisor).le
  · exact le_rfl

lemma Range.testB_max (h : Range a b) {n : ℕ} (hn : 4 ≤ n) :
    testB a b n ≤ 8/3 * table a b (n-3) 3 := by
  rw [testB,ite_eq_left hn,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (h.nonneg _ _)
  exact ((div_le_iff₀ h.divisor).mpr h.triple.le)

lemma Range.triple_tail (h : Range a b) {i : ℕ} (hi : 3 ≤ i) :
    8/3 * (expTerm a i * expTerm b 3) ≤ P a b (i+3) := by
  unfold P
  induction i, hi using Nat.le_induction with
  | base => exact h.six.le
  | succ i hi ih =>
    have w : (3:ℝ) ≤ i := by exact_mod_cast hi
    have r : ((i:ℝ)+4) * expTerm a (i+1) ≤ (a+b) * expTerm a i := by
      have t := mul_le_mul_of_nonneg_right
        (show (i:ℝ)+4 ≤ 2*(i+1) by linarith) (expTerm_pos h.apos (i+1)).le
      linarith [expTerm_succ a i,mul_le_mul_of_nonneg_right h.order (expTerm_pos h.apos i).le]
    have m := expTerm_succ (a+b) (i+3)
    push_cast at m
    rw [show i+1+3 = i+3+1 by omega]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < i+4)
    linarith [mul_le_mul_of_nonneg_right r (expTerm_pos h.bpos 3).le,
      mul_le_mul_of_nonneg_left ih (add_pos h.apos h.bpos).le]

lemma Range.triple_space (h : Range a b) {n : ℕ} (hn : 4 ≤ n) :
    testA a b n + 8/3 * table a b (n-3) 3 ≤ P a b n := by
  by_cases w : n ≤ 6
  · interval_cases n
    · exact h.four.le
    · rw [testA,ite_eq_right (by decide),zero_add]
      exact h.five.le
    · rw [testA,ite_eq_right (by decide),zero_add]
      have e : table a b (6-3) 3 = expTerm a 3 * expTerm b 3 := by
        norm_num [table,adjust,Upper.corner]
      rw [e]
      exact h.six.le
  rw [testA,ite_eq_right (by omega),zero_add,far_left a b (by omega),adjust_right _ _ (by decide),
    add_zero]
  have t := h.triple_tail (i := n-3) (by omega)
  rwa [show n-3+3 = n by omega] at t

theorem Range.test_capacity (h : Range a b) {n : ℕ} (hn : 4 ≤ n) :
    testA a b n + testB a b n ≤ P a b n :=
  (add_le_add le_rfl (h.testB_max hn)).trans (h.triple_space hn)

theorem Range.pair_success (h : Range a b) {n : ℕ} (_hn : 4 ≤ n) :
    testA a b n * (1-u a b / P a b 2) ≤ table a b 2 (n-2) := by
  unfold testA
  split
  · next e =>
    subst n
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (h.ppos _).ne']
    exact h.pair.le
  · rw [zero_mul]
    exact h.nonneg _ _

theorem Range.triple_success (h : Range a b) {n : ℕ} (hn : 4 ≤ n) :
    testB a b n * (1-v b / P a b 3) ≤ table a b (n-3) 3 := by
  rw [testB,ite_eq_left hn,mul_assoc]
  refine mul_le_of_le_one_right (h.nonneg _ _) ?_
  have e := h.eligible
  rw [div_mul_eq_mul_div,div_le_iff₀ h.divisor,mul_sub,mul_one,one_mul,
    mul_div_cancel₀ _ (h.ppos _).ne']
  linarith

theorem Range.testA_sum (_h : Range a b) : HasSum (testA a b) (P a b 2) :=
  Upper.single_sum 4 (P a b 2)

theorem Range.testB_sum (h : Range a b) : HasSum (testB a b) (P a b 3) := by
  have m : HasSum (fun i => table a b (i+1) 3) (Q a b - v b) := by
    have e : table a b 0 3 = v b := (axes a b).2.2.2.2.2.2
    rw [hasSum_nat_add_iff (f := fun i => table a b i 3) 1,Finset.sum_range_one,e,sub_add_cancel]
    have z := h.col 3
    rw [z_eq] at z
    exact z
  have g := m.mul_right (P a b 3 / (Q a b - v b))
  rw [mul_div_cancel₀ _ h.divisor.ne'] at g
  have r : HasSum (fun i => testB a b (i+4)) (P a b 3) := by
    refine g.congr_fun fun i => ?_
    rw [testB,ite_eq_left (by omega),show i+4-3 = i+1 by omega]
  rw [hasSum_nat_add_iff] at r
  have e : ∑ i ∈ Finset.range 4, testB a b i = 0 := Finset.sum_eq_zero fun i hi =>
    ite_eq_right (not_le.mpr (Finset.mem_range.mp hi))
  rwa [e,add_zero] at r

end Tilt
end FinitePoissonSplitting
