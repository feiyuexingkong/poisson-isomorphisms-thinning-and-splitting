module

public import CriticalData

@[expose] public section

/-! # Subtracting the reservations in upper-tail coordinates -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


def rawA (a b : ℝ) (K i : ℕ) :=
  if i ≤ K then poissonTail (a+b) (K+2) else poissonTail a i

def rawB (a b : ℝ) (K n : ℕ) := poissonTail (a+b) (max (K+2) n)

def rows (a b : ℝ) (K R M i : ℕ) :=
  rawA a b K i - foldTail a R i * poissonTail b (M+1)
def totals (a b : ℝ) (K R M n : ℕ) :=
  rawB a b K n - bankTail a b R M n

variable {a b : ℝ} {K R M i n : ℕ}

namespace TailData
variable (h : TailData a b K R M)
include h

lemma total_diff (hn : K+2 ≤ n) :
    totals a b K R M n - totals a b K R M (n+1) =
    mass (a+b) n - diag (bank a b R M) n := by
  rw [totals,totals,rawB,rawB,max_eq_right hn,max_eq_right (show K+2 ≤ n+1 by omega),
    poissonTail_succ (a+b) n,← bankTail_diff h.pa.le h.pb.le]
  ring

lemma total_initial (hn : n ≤ K+2) :
    totals a b K R M n = poissonTail (a+b) (K+2) - poissonTail b (M+1) := by
  rw [totals,rawB,max_eq_left hn,bankTail_small a b (by have := h.Klt; omega)]

lemma totals_drop (hn : K+2 ≤ n) :
    mass b 3 * mass a (n-3) ≤
    totals a b K R M n - totals a b K R M (n+1) := by
  rw [h.total_diff hn]
  exact residual_atom h.pa.le h.pb.le h.Mthree h.fits (by have := h.Klo; omega)

lemma total_mono : Antitone (totals a b K R M) := by
  apply antitone_nat_of_succ_le
  intro n
  rcases lt_or_ge n (K+2) with e|e
  · rw [h.total_initial (by omega),h.total_initial e.le]
  exact sub_nonneg.mp ((mul_nonneg (mass_nonneg h.pb.le _) (mass_nonneg h.pa.le _)).trans
    (h.totals_drop e))

lemma total_decay : Tendsto (totals a b K R M) atTop (𝓝 0) := by
  have u : Tendsto (rawB a b K) atTop (𝓝 0) := by
    refine (tendsto_sum_nat_add (mass (a+b))).congr' ?_
    filter_upwards [eventually_ge_atTop (K+2)] with i hi
    rw [rawB,max_eq_right hi]
    rfl
  have v : Tendsto (bankTail a b R M) atTop (𝓝 0) := by
    have f : Tendsto (poissonTail a) atTop (𝓝 0) := tendsto_sum_nat_add (mass a)
    have g : Tendsto (fun i => poissonTail b (i+1)) atTop (𝓝 0) :=
      (tendsto_sum_nat_add (mass b)).comp (tendsto_add_atTop_nat 1)
    rw [Metric.tendsto_atTop]
    intro ε he
    obtain ⟨k,hk⟩ := eventually_atTop.1 (((f.add g).eventually (gt_mem_nhds (show (0:ℝ)+0 < ε by linarith))))
    refine ⟨k+k+R+1,fun n hn => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (bankTail_nonneg h.pa.le h.pb.le _ _ _)]
    have w := ((mass_hasSum b).mul_left (poissonTail a k)).add (high_sum b k)
    rw [mul_one] at w
    refine lt_of_le_of_lt ?_ (hk k le_rfl)
    show bankTail a b R M n ≤ poissonTail a k + poissonTail b (k+1)
    rw [bankTail,← w.tsum_eq]
    refine (convTail_summable (fold_pos h.pa.le R) (fold_le h.pa.le R)
      (high_ge h.pb.le M) (high_sum b M).summable n).tsum_le_tsum (fun j => ?_) w.summable
    by_cases y : k < j
    · rw [show high b k j = mass b j from ite_eq_left y]
      exact (mul_le_of_le_one_right (high_ge h.pb.le _ _) (fold_le h.pa.le _ _)).trans
        ((high_le h.pb.le _ _).trans (le_add_of_nonneg_left
          (mul_nonneg (poissonTail_nonneg h.pa.le _) (mass_nonneg h.pb.le _))))
    have e : R < n-j := by omega
    rw [foldTail,ite_eq_right e.not_ge,mul_comm (high b M j)]
    exact (mul_le_mul (poissonTail_antitone h.pa.le (by omega : k ≤ n-j))
      (high_le h.pb.le _ _) (high_ge h.pb.le _ _) (poissonTail_nonneg h.pa.le _)).trans
        (le_add_of_nonneg_right (high_ge h.pb.le _ _))
  unfold totals
  simpa only [sub_zero] using u.sub v

lemma total_nonneg (n : ℕ) : 0 ≤ totals a b K R M n := by
  apply le_of_tendsto h.total_decay
  filter_upwards [eventually_ge_atTop n] with i hi
  exact h.total_mono hi

lemma total_upper (n : ℕ) : totals a b K R M n ≤ poissonTail (a+b) n :=
  (sub_le_self _ (bankTail_nonneg h.pa.le h.pb.le _ _ _)).trans
    (poissonTail_antitone (add_pos h.pa h.pb).le (le_max_right ..))

end TailData

end Closing
end FinitePoissonSplitting
