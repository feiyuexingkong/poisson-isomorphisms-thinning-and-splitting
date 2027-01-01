module

public import UpperCorner

@[expose] public section

/-!
# Capacities for one pair test and a column of triple tests
-/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Upper

def P (c : ℝ) (n : ℕ) := expTerm (c+c) n
def Q (c : ℝ) (n : ℕ) := exp c * expTerm c n

def testA (c : ℝ) (n : ℕ) := if n = 4 then P c 2 else 0
def testB (c : ℝ) (n : ℕ) :=
  if 4 ≤ n then table c (n-3) 3 * (P c 3 / (Q c 3 - v c)) else 0

variable {c : ℝ}

lemma p_two (c : ℝ) : P c 2 = 4*x c := by norm_num [P,expTerm,x,Nat.factorial]; ring
lemma p_three (c : ℝ) : P c 3 = 8*z c := by norm_num [P,expTerm,z,Nat.factorial]; ring
lemma q_three (c : ℝ) : Q c 3 = exp c * z c := by norm_num [Q,expTerm,z,Nat.factorial]

lemma Range.p_pos (h : Range c) (n : ℕ) : 0 < P c n := expTerm_pos (add_pos h.pos h.pos) _

lemma Range.pair_ratio (h : Range c) : 0 < u c / P c 2 ∧ u c / P c 2 < 1 := by
  have e := h.alpha_pos
  rw [alpha,← p_two] at e
  exact ⟨div_pos h.u_pos (h.p_pos _),(div_lt_one (h.p_pos _)).mpr (by linarith)⟩

lemma Range.triple_ratio (h : Range c) : 0 < v c / P c 3 ∧ v c / P c 3 < 1 := by
  have e := h.beta_pos
  rw [beta,← p_three] at e
  exact ⟨div_pos (by unfold v; linarith [h.y]) (h.p_pos _),
    (div_lt_one (h.p_pos _)).mpr (by linarith)⟩

lemma Range.divisor (h : Range c) : 0 < Q c 3 - v c := by
  rw [q_three]
  linarith [h.z_lower,h.v_space]

lemma Range.testA_nonneg (h : Range c) (n : ℕ) : 0 ≤ testA c n := by
  unfold testA
  split
  · exact (h.p_pos 2).le
  · exact le_rfl

lemma Range.testB_nonneg (h : Range c) (n : ℕ) : 0 ≤ testB c n := by
  unfold testB
  split
  · exact mul_nonneg (h.nonneg _ _) (div_pos (h.p_pos _) h.divisor).le
  · exact le_rfl

lemma Range.testB_max (h : Range c) {n : ℕ} (hn : 4 ≤ n) :
    testB c n ≤ 8/3 * table c (n-3) 3 := by
  rw [testB,ite_eq_left hn,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (h.nonneg _ _)
  rw [div_le_iff₀ h.divisor,p_three,q_three]
  linarith [h.v_space]

lemma Range.triple_tail (h : Range c) {i : ℕ} (hi : 3 ≤ i) :
    8/3 * (expTerm c i * expTerm c 3) ≤ P c (i+3) := by
  unfold P
  induction i, hi using Nat.le_induction with
  | base =>
    norm_num [expTerm,Nat.factorial]
    linarith [pow_nonneg h.pos.le 6]
  | succ i hi ih =>
    have w : (3:ℝ) ≤ i := by exact_mod_cast hi
    have r : ((i:ℝ)+4) * expTerm c (i+1) ≤ 2*c * expTerm c i := by
      have t := mul_le_mul_of_nonneg_right
        (show (i:ℝ)+4 ≤ 2*(i+1) by linarith) (expTerm_pos h.pos (i+1)).le
      linarith [expTerm_succ c i]
    have m := expTerm_succ (c+c) (i+3)
    push_cast at m
    rw [show i+1+3 = i+3+1 by omega]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < i+4)
    linarith [mul_le_mul_of_nonneg_right r (expTerm_pos h.pos 3).le,
      mul_le_mul_of_nonneg_left ih h.pos.le]

lemma Range.triple_space (h : Range c) {n : ℕ} (hn : 4 ≤ n) :
    testA c n + 8/3 * table c (n-3) 3 ≤ P c n := by
  by_cases w : n ≤ 6
  · interval_cases n
    · rw [testA,ite_eq_left rfl,p_two,h.corner_formula (by decide) (by decide)]
      exact h.q13_space
    · rw [testA,ite_eq_right (by decide),zero_add,h.corner_formula (by decide) (by decide)]
      exact h.q23_space
    · rw [testA,ite_eq_right (by decide),zero_add,h.corner_formula (by decide) (by decide)]
      have t := h.triple_tail (i := 3) le_rfl
      simpa [lowEntry,z,expTerm,Nat.factorial,sq] using t
  rw [testA,ite_eq_right (by omega),zero_add,h.far_left (by omega),shift_right _ _ (by decide),
    add_zero]
  have t := h.triple_tail (i := n-3) (by omega)
  rwa [show n-3+3 = n by omega] at t

theorem Range.test_capacity (h : Range c) {n : ℕ} (hn : 4 ≤ n) :
    testA c n + testB c n ≤ P c n :=
  (add_le_add le_rfl (h.testB_max hn)).trans (h.triple_space hn)

theorem Range.pair_success (h : Range c) {n : ℕ} (_hn : 4 ≤ n) :
    testA c n * (1-u c / P c 2) ≤ table c 2 (n-2) := by
  unfold testA
  split
  · next e =>
    subst n
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (h.p_pos _).ne',p_two,
      h.corner_formula (by decide) (by decide)]
    exact h.q22_space
  · rw [zero_mul]
    exact h.nonneg _ _

theorem Range.triple_success (h : Range c) {n : ℕ} (hn : 4 ≤ n) :
    testB c n * (1-v c / P c 3) ≤ table c (n-3) 3 := by
  rw [testB,ite_eq_left hn,mul_assoc]
  refine mul_le_of_le_one_right (h.nonneg _ _) ?_
  have e : P c 3 ≤ Q c 3 := by
    rw [p_three,q_three]
    exact mul_le_mul_of_nonneg_right h.y (by linarith [h.z_lower])
  rw [div_mul_eq_mul_div,div_le_iff₀ h.divisor,mul_sub,mul_one,one_mul,
    mul_div_cancel₀ _ (h.p_pos _).ne']
  linarith

lemma single_sum (j : ℕ) (w : ℝ) : HasSum (fun n : ℕ => if n = j then w else 0) w := by
  let f := fun n : ℕ => if n = j then w else 0
  have q : HasSum f (∑ n ∈ ({j} : Finset ℕ), f n) :=
    hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right (by simpa using hn)
  simpa only [f,Finset.sum_singleton,ite_true] using q

theorem Range.testA_sum (_h : Range c) : HasSum (testA c) (P c 2) :=
  single_sum 4 (P c 2)

theorem Range.testB_sum (h : Range c) : HasSum (testB c) (P c 3) := by
  have m : HasSum (fun i => table c (i+1) 3) (Q c 3 - v c) := by
    rw [hasSum_nat_add_iff (f := fun i => table c i 3) 1,Finset.sum_range_one,
      h.corner_formula (by decide) (by decide)]
    change HasSum (fun i => table c i 3) (Q c 3 - v c + v c)
    rw [sub_add_cancel]
    exact h.col 3
  have g := m.mul_right (P c 3 / (Q c 3 - v c))
  rw [mul_div_cancel₀ _ h.divisor.ne'] at g
  have r : HasSum (fun i => testB c (i+4)) (P c 3) := by
    refine g.congr_fun fun i => ?_
    rw [testB,ite_eq_left (by omega),show i+4-3 = i+1 by omega]
  rw [hasSum_nat_add_iff] at r
  have e : ∑ i ∈ Finset.range 4, testB c i = 0 := Finset.sum_eq_zero fun i hi =>
    ite_eq_right (not_le.mpr (Finset.mem_range.mp hi))
  rwa [e,add_zero] at r

theorem Range.axes (h : Range c) {n : ℕ} (hn : 4 ≤ n) :
    table c n 0 = 0 ∧ table c 0 n = 0 := by
  have r : (4:ℝ) ≤ n := by exact_mod_cast hn
  have k : c < (n:ℝ) := by linarith [h.high]
  rw [h.far_left hn,h.far_right _ hn,shift_axis k,expTerm_zero,mul_one,add_neg_cancel]
  exact ⟨rfl,rfl⟩

end Upper
end FinitePoissonSplitting
