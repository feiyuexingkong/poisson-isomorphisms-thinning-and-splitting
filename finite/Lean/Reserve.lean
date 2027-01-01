module

public import CountOverlap

@[expose] public section

/-! # Folding the first rows of the independent high-column tail -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


def foldTail (a : ℝ) (R i : ℕ) := if i ≤ R then 1 else poissonTail a i
def foldRow (a : ℝ) (R i : ℕ) := foldTail a R i - foldTail a R (i+1)
def high (b : ℝ) (M j : ℕ) := if M < j then mass b j else 0

def bank (a b : ℝ) (R M : ℕ) : Table :=
  fun i j => foldRow a R i * high b M j

def bankTail (a b : ℝ) (R M n : ℕ) :=
  ∑' j, high b M j * foldTail a R (n-j)

variable {a b : ℝ} {i j n R M : ℕ}

lemma high_ge (hb : 0 ≤ b) (M j : ℕ) : 0 ≤ high b M j := by
  unfold high
  split
  · exact mass_nonneg hb _
  · exact le_rfl

lemma high_le (hb : 0 ≤ b) (M j : ℕ) : high b M j ≤ mass b j := by
  unfold high
  split
  · exact le_rfl
  · exact mass_nonneg hb _

lemma high_sum (b : ℝ) (M : ℕ) : HasSum (high b M) (poissonTail b (M+1)) := by
  have s : HasSum (fun j => high b M (j+(M+1))) (poissonTail b (M+1)) :=
    (mass_tail_summable b (M+1)).hasSum.congr_fun fun j => ite_eq_left (by omega)
  have h := (hasSum_nat_add_iff (f := high b M) (M+1)).mp s
  rw [Finset.sum_eq_zero (fun j hj => show high b M j = 0 from
    ite_eq_right (by have p := Finset.mem_range.mp hj; omega)),add_zero] at h
  exact h

lemma fold_ge (ha : 0 ≤ a) (R i : ℕ) : poissonTail a i ≤ foldTail a R i := by
  unfold foldTail
  split
  · exact poissonTail_le_one ha _
  · exact le_rfl

lemma fold_pos (ha : 0 ≤ a) (R i : ℕ) : 0 ≤ foldTail a R i :=
  (poissonTail_nonneg ha i).trans (fold_ge ha R i)

lemma fold_le (ha : 0 ≤ a) (R i : ℕ) : foldTail a R i ≤ 1 := by
  unfold foldTail
  split
  · exact le_rfl
  · exact poissonTail_le_one ha _

lemma fold_mono (ha : 0 ≤ a) (R : ℕ) : Antitone (foldTail a R) := by
  intro i j hij
  by_cases hi : i ≤ R
  · rw [show foldTail a R i = 1 from ite_eq_left hi]
    exact fold_le ha R j
  rw [foldTail,foldTail,ite_eq_right hi,ite_eq_right (show ¬j ≤ R by omega)]
  exact poissonTail_antitone ha hij

lemma foldRow_nonneg (ha : 0 ≤ a) (R i : ℕ) : 0 ≤ foldRow a R i :=
  sub_nonneg.mpr (fold_mono ha R (Nat.le_succ i))

lemma foldRow_small (a : ℝ) (hi : i < R) : foldRow a R i = 0 := by
  rw [foldRow,foldTail,foldTail,ite_eq_left hi.le,ite_eq_left (show i+1 ≤ R by omega),sub_self]

lemma foldRow_large (a : ℝ) (hi : R < i) : foldRow a R i = mass a i := by
  rw [foldRow,foldTail,foldTail,ite_eq_right hi.not_ge,
    ite_eq_right (show ¬ i+1 ≤ R by omega),poissonTail_succ a i,add_sub_cancel_right]

lemma foldRow_le (ha : 0 ≤ a) (R i : ℕ) : foldRow a R i ≤ 1 :=
  (sub_le_self _ (fold_pos ha _ _)).trans (fold_le ha _ _)

lemma foldRow_sum (ha : 0 ≤ a) (R : ℕ) : HasSum (foldRow a R) 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (foldRow_nonneg ha R) _).mpr
  have m : Tendsto (foldTail a R) atTop (𝓝 0) := by
    refine (tendsto_sum_nat_add (mass a)).congr' ?_
    filter_upwards [eventually_gt_atTop R] with i hi
    exact (ite_eq_right hi.not_ge).symm
  have e : foldTail a R 0 = 1 := ite_eq_left (Nat.zero_le _)
  simpa only [foldRow, Finset.sum_range_sub',e,sub_zero] using
    (tendsto_const_nhds (x := (1:ℝ))).sub m

lemma bank_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (R M i j : ℕ) : 0 ≤ bank a b R M i j :=
  mul_nonneg (foldRow_nonneg ha _ _) (high_ge hb _ _)

lemma bank_row (a b : ℝ) (R M i : ℕ) :
    HasSum (bank a b R M i) (foldRow a R i * poissonTail b (M+1)) :=
  (high_sum b M).mul_left _

lemma bank_col (ha : 0 ≤ a) (b : ℝ) (R M j : ℕ) :
    HasSum (fun i => bank a b R M i j) (high b M j) := by
  simpa only [one_mul,bank] using (foldRow_sum ha R).mul_right (high b M j)

end Closing
end FinitePoissonSplitting
