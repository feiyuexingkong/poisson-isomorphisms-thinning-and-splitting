module

public import SmallMoves

@[expose] public section

/-!
# The compact block count table for the translation action

All three projections use unnormalized Poisson masses. The interface
keeps the low-count cutoff variable so the realization theorem can also
accept other count plans.
-/

open Real FinitePoissonSplitting
noncomputable section
namespace PoissonGroups

structure CountPlan (a b : ℝ) (m : ℕ) where
  t : Table
  nonneg : ∀ i j, 0 ≤ t i j
  row : ∀ i, HasSum (t i) (exp b * expTerm a i)
  col : ∀ j, HasSum (fun i => t i j) (exp a * expTerm b j)
  diagonal : ∀ n, diag t n = expTerm (a+b) n
  intact : ∀ n, n ≤ m → t n 0 = expTerm (a+b) n
  strict : t (m+1) 0 < expTerm (a+b) (m+1)
  left_slack : ∀ i, 0 < t i 0 → 3 * expTerm (a+b) i < exp b * expTerm a i
  right_slack : ∀ j, 0 < t 0 j → 3 * expTerm (a+b) j < exp a * expTerm b j

/-- Correct both tails, then move every input of size one or two to A. -/
def blockTable (a b : ℝ) : Table := fun i j =>
  expTerm a i * expTerm b j + shift a i j + shift b j i + low a b i j

variable {a b : ℝ}

lemma Scale.swap (h : Scale a b) (hle : b ≤ a) : Scale b a :=
  ⟨h.dmin,h.cmin,by nlinarith [h.cmin,h.dmin]⟩

lemma blockTable_row (h : Scale a b) (i : ℕ) :
    HasSum (blockTable a b i) (exp b * expTerm a i) := by
  have p := ((((expTerm_hasSum b).mul_left (expTerm a i)).add (shift_row a i)).add
    (shift_col h.dmin i)).add (low_row a b i)
  rw [add_zero,add_zero,add_zero,mul_comm (expTerm a i)] at p
  exact p

lemma blockTable_col (h : Scale a b) (j : ℕ) :
    HasSum (fun i => blockTable a b i j) (exp a * expTerm b j) := by
  have p := ((((expTerm_hasSum a).mul_right (expTerm b j)).add (shift_col h.cmin j)).add
    (shift_row b j)).add (low_col a b j)
  rw [add_zero,add_zero,add_zero] at p
  exact p

lemma blockTable_diag (h : Scale a b) (n : ℕ) :
    diag (blockTable a b) n = expTerm (a+b) n := by
  unfold blockTable
  rw [diag_add, diag_add, diag_add, diag_flip (shift b),
      shift_diag h.cmin, shift_diag h.dmin, low_diag, add_zero,add_zero,add_zero]
  exact expTerm_add a b n

lemma blockTable_nonneg (h : Scale a b) (hle : b ≤ a) (i j : ℕ) :
    0 ≤ blockTable a b i j := by
  unfold blockTable
  by_cases hi : 7 < i
  · rw [low_left _ _ (by omega),shift_right b _ (by omega),add_zero,add_zero]
    exact h.shift_nonneg _ _
  rw [shift_left h.cmin (by omega),add_zero]
  by_cases hj : 7 < j
  · rw [low_right _ _ _ (by omega),add_zero,mul_comm]
    exact (h.swap hle).shift_nonneg _ _
  rw [shift_left h.dmin (by omega),add_zero]
  exact low_nonneg hle h.dmin i j

lemma blockTable_intact (h : Scale a b) (n : ℕ) (hn : n ≤ 2) :
    blockTable a b n 0 = expTerm (a+b) n := by
  unfold blockTable
  rw [shift_left h.cmin (by omega),shift_left h.dmin (by decide)]
  interval_cases n <;> norm_num [low,expTerm,Nat.factorial]
  ring

lemma blockTable_strict (h : Scale a b) :
    blockTable a b 3 0 < expTerm (a+b) 3 := by
  unfold blockTable
  rw [shift_left h.cmin (by decide),shift_left h.dmin (by decide)]
  have hp := h.cpos
  have hq := h.dpos
  norm_num [low,expTerm,Nat.factorial]
  have pos : 0 < a^2*b/2 + a*b^2/2 + b^3/6 := by positivity
  linarith [sq_nonneg b]

lemma blockTable_left (h : Scale a b) (i : ℕ) (hi : a < i) :
    blockTable a b i 0 = 0 := by
  have big : 4 < i := by
    have : (4:ℝ) < i := by linarith [h.cmin]
    exact_mod_cast this
  unfold blockTable
  rw [low_left _ _ big,shift_left h.dmin (by decide),shift_axis hi,expTerm_zero]
  ring

lemma blockTable_right (h : Scale a b) (j : ℕ) (hj : b < j) :
    blockTable a b 0 j = 0 := by
  have big : 3 < j := by
    have : (3:ℝ) < j := by linarith [h.dmin]
    exact_mod_cast this
  unfold blockTable
  rw [low_right _ _ _ big,shift_left h.cmin (by decide),shift_axis hj,expTerm_zero]
  ring

/-- Lemma 3.1, applied with the two-coordinate code. -/
def translationPlan (h : Scale a b) (hle : b ≤ a) : CountPlan a b 2 where
  t := blockTable a b
  nonneg := blockTable_nonneg h hle
  row := blockTable_row h
  col := blockTable_col h
  diagonal := blockTable_diag h
  intact := blockTable_intact h
  strict := blockTable_strict h
  left_slack i hi := h.endpoint_gap (le_of_not_gt fun gt =>
    hi.ne' (blockTable_left h i gt))
  right_slack j hj := by
    rw [add_comm a b]
    exact (h.swap hle).endpoint_gap (le_of_not_gt fun gt =>
      hj.ne' (blockTable_right h j gt))

theorem translationPlan_far (h : Scale a b) (hle : b ≤ a) {i j : ℕ}
    (hi : a < i) (hj : b < j) :
    (translationPlan h hle).t i j = expTerm a i * expTerm b j := by
  have h1 : 4 < i := by
    have : (4:ℝ) < i := by linarith [h.cmin]
    exact_mod_cast this
  have h2 : 3 < j := by
    have : (3:ℝ) < j := by linarith [h.dmin]
    exact_mod_cast this
  change blockTable a b i j = _
  unfold blockTable
  rw [low_left _ _ h1,shift_right a _ (by omega),shift_right b _ (by omega)]
  ring

end PoissonGroups
