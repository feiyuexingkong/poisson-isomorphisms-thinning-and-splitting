module

public import Reserve

@[expose] public section

/-! # Upper tails of a discrete convolution -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


def convTail (A r : ℕ → ℝ) (n : ℕ) := ∑' j, r j * A (n-j)

variable {A r : ℕ → ℝ} {a b : ℝ} {R M i j n : ℕ}

lemma convTail_summable (ap : ∀ i, 0 ≤ A i) (aq : ∀ i, A i ≤ 1)
    (rp : ∀ j, 0 ≤ r j) (sr : Summable r) (n : ℕ) :
    Summable (fun j => r j * A (n-j)) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (rp j) (ap _))
    (fun j => mul_le_of_le_one_right (rp j) (aq _)) sr

lemma convTail_diff (ap : ∀ i, 0 ≤ A i) (aq : ∀ i, A i ≤ 1)
    (rp : ∀ j, 0 ≤ r j) (sr : Summable r) (n : ℕ) :
    convTail A r n - convTail A r (n+1) =
      diag (fun i j => (A i - A (i+1)) * r j) n := by
  rw [convTail,convTail,← (convTail_summable ap aq rp sr n).tsum_sub
    (convTail_summable ap aq rp sr (n+1)),← diag_flip,diag,tsum_eq_sum (s := Finset.range (n+1))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h := Finset.mem_range.mp hi
    rw [show n+1-i = n-i+1 by omega]
    ring
  · intro j hj
    have h := mt Finset.mem_range.mpr hj
    rw [show n-j=0 by omega,show n+1-j=0 by omega,sub_self]

lemma poisson_conv (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    poissonTail (a+b) n = convTail (poissonTail a) (mass b) n := by
  induction n with
  | zero => simp [convTail,(mass_hasSum b).tsum_eq]
  | succ n ih =>
    have e := convTail_diff (poissonTail_nonneg ha) (poissonTail_le_one ha)
      (mass_nonneg hb) (mass_summable b) n
    have h (i) : poissonTail a i - poissonTail a (i+1) = mass a i := by
      rw [poissonTail_succ a i,add_sub_cancel_right]
    simp only [h,diag,mass_add] at e
    linarith [poissonTail_succ (a+b) n]

lemma bankTail_diff (ha : 0 ≤ a) (hb : 0 ≤ b) (R M n : ℕ) :
    bankTail a b R M n - bankTail a b R M (n+1) = diag (bank a b R M) n :=
  convTail_diff (fold_pos ha R) (fold_le ha R) (high_ge hb M) (high_sum b M).summable n

lemma bankTail_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (R M n : ℕ) :
    0 ≤ bankTail a b R M n :=
  tsum_nonneg fun _ => mul_nonneg (high_ge hb _ _) (fold_pos ha _ _)

lemma bankTail_small (a b : ℝ) (hn : n ≤ R+M+1) :
    bankTail a b R M n = poissonTail b (M+1) := by
  rw [bankTail,← (high_sum b M).tsum_eq]
  apply tsum_congr
  intro j
  by_cases hj : M < j
  · rw [foldTail,ite_eq_left (show n-j ≤ R by omega),mul_one]
  rw [high,ite_eq_right hj,zero_mul]

lemma bankTail_upper (ha : 0 ≤ a) (hb : 0 ≤ b) (R M i : ℕ) :
    poissonTail (a+b) (i+M) - bankTail a b R M (i+M) ≤
      poissonTail a i * (1-poissonTail b (M+1)) := by
  have d := convTail_summable (poissonTail_nonneg ha) (poissonTail_le_one ha)
    (mass_nonneg hb) (mass_summable b) (i+M)
  have f := convTail_summable (fold_pos ha R) (fold_le ha R)
    (high_ge hb M) (high_sum b M).summable (i+M)
  have g := ((mass_hasSum b).sub (high_sum b M)).mul_left (poissonTail a i)
  rw [poisson_conv ha hb,convTail,bankTail,← d.tsum_sub f,← g.tsum_eq]
  refine (d.sub f).tsum_le_tsum (fun j => ?_) g.summable
  by_cases hj : M < j
  · rw [high,ite_eq_left hj,sub_self,mul_zero]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (fold_ge ha _ _) (mass_nonneg hb _))
  rw [high,ite_eq_right hj,zero_mul,sub_zero,sub_zero,mul_comm]
  exact mul_le_mul_of_nonneg_right (poissonTail_antitone ha (by omega)) (mass_nonneg hb _)

end Closing
end FinitePoissonSplitting
