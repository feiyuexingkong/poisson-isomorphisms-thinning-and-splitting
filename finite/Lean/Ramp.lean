module

public import Profile

@[expose] public section

/-! # A ramp with fixed width near the mode and a linear lower region -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Completion


variable {a ε u : ℝ}

def level (a ε : ℝ) (i : ℕ) := min 1 (max 0 ((a-i-1)*(ε/10)))
def up (a : ℝ) (i : ℕ) := max 0 (((i:ℝ)-4)/a)
def positive (a ε : ℝ) (i : ℕ) := up a i * level a ε i
def negative (a ε : ℝ) (i : ℕ) := 1-level a ε i
def ramp (a ε u : ℝ) (i : ℕ) := u * positive a ε i - negative a ε i

lemma level_ge (a ε : ℝ) (i : ℕ) : 0 ≤ level a ε i :=
  le_min zero_le_one (le_max_left ..)
lemma level_le (a ε : ℝ) (i : ℕ) : level a ε i ≤ 1 := min_le_left ..
lemma level_end (he : 0 < ε) {i : ℕ} (hi : a ≤ (i:ℝ)+1) : level a ε i = 0 := by
  rw [level,max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
    min_eq_right zero_le_one]

lemma level_full (he : 0 < ε) {i : ℕ} (hi : (i:ℝ)+1+10/ε ≤ a) :
    level a ε i = 1 := by
  have h := (div_le_iff₀ he).mp (show 10/ε ≤ a-i-1 by linarith)
  exact min_eq_left ((show 1 ≤ (a-i-1)*(ε/10) by linarith).trans (le_max_right ..))

lemma level_change (he : 0 < ε) (a : ℝ) (i : ℕ) :
    level a ε i - level a ε (i+1) ≤ ε/10 := by
  simp only [level,Nat.cast_add_one]
  simp only [min_def,max_def]
  split_ifs <;> linarith

lemma up_ge (a : ℝ) (i : ℕ) : 0 ≤ up a i := le_max_left ..
lemma up_bound (ha : 0 < a) (i : ℕ) : up a i ≤ (i:ℝ)/a :=
  max_le (by positivity) (div_le_div_of_nonneg_right (by linarith) ha.le)
lemma up_le (ha : 0 < a) {i : ℕ} (hi : (i:ℝ) ≤ a) : up a i ≤ 1 :=
  (up_bound ha i).trans ((div_le_one ha).mpr hi)
lemma positive_bound (ha : 0 < a) (ε : ℝ) (i : ℕ) : positive a ε i ≤ (i:ℝ)/a :=
  (mul_le_of_le_one_right (up_ge _ _) (level_le _ _ _)).trans (up_bound ha i)
lemma positive_le (ha : 0 < a) (he : 0 < ε) (i : ℕ) : positive a ε i ≤ 1 := by
  by_cases hi : a ≤ (i:ℝ)+1
  · simp [positive,level_end he hi]
  exact (positive_bound ha _ _).trans ((div_le_one ha).mpr (by linarith))
lemma positive_ge (a ε : ℝ) (i : ℕ) : 0 ≤ positive a ε i :=
  mul_nonneg (up_ge _ _) (level_ge _ _ _)
lemma negative_ge (a ε : ℝ) (i : ℕ) : 0 ≤ negative a ε i :=
  sub_nonneg.mpr (level_le _ _ _)
lemma negative_le (a ε : ℝ) (i : ℕ) : negative a ε i ≤ 1 :=
  sub_le_self _ (level_ge _ _ _)

lemma up_ratio (ha : 0 < a) {i : ℕ} (hi : (i:ℝ)+1 ≤ a) :
    up a i ≤ a / ((i:ℝ)+1) * up a (i+1) := by
  have p : up a i ≤ up a (i+1) := by
    unfold up
    apply max_le_max le_rfl
    apply div_le_div_of_nonneg_right _ ha.le
    push_cast
    linarith
  exact p.trans (le_mul_of_one_le_left (up_ge _ _) ((one_le_div (by positivity)).mpr hi))

lemma positive_step (ha : 0 < a) (he : 0 < ε) (i : ℕ) :
    positive a ε i - a/((i:ℝ)+1)*positive a ε (i+1) ≤ ε/10 := by
  by_cases hi : a ≤ (i:ℝ)+1
  · have t : a ≤ ((i+1:ℕ):ℝ)+1 := by push_cast; linarith
    rw [positive,positive,level_end he hi,level_end he t]
    linarith
  have e := mul_le_mul_of_nonneg_left (level_change he a i) (up_ge a i)
  have p := mul_le_mul_of_nonneg_right (up_ratio ha (not_le.mp hi).le) (level_ge a ε (i+1))
  unfold positive
  linarith [mul_le_of_le_one_left (show 0 ≤ ε/10 by positivity)
    (up_le ha (i := i) (by linarith))]

end Completion
end FinitePoissonSplitting
