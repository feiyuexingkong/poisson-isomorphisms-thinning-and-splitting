module

public import MatchedTails

@[expose] public section

/-! # The row comparison after reserving every large column -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b : ℝ} {K R M i n : ℕ}

lemma tail_geom (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (hi : a ≤ r*((i:ℝ)+1)) :
    poissonTail a i ≤ mass a i / (1-r) := by
  have z (j : ℕ) : mass a (j+i+1) ≤ r * mass a (j+i) := by
    have l : (i:ℝ)+1 ≤ ((j+i:ℕ):ℝ)+1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
    apply (mul_le_mul_iff_right₀ (show 0 < ((j+i:ℕ):ℝ)+1 by positivity)).mp
    rw [mass_succ,mul_left_comm]
    have m := mul_le_mul_of_nonneg_left l hr
    linarith [mul_le_mul_of_nonneg_right (hi.trans m) (mass_nonneg ha.le (j+i))]
  have y : poissonTail a (i+1) ≤ r*poissonTail a i := by
    rw [poissonTail,poissonTail,← tsum_mul_left]
    exact (mass_tail_summable a (i+1)).tsum_le_tsum z ((mass_tail_summable a i).mul_left _)
  rw [le_div_iff₀ (sub_pos.mpr hu)]
  linarith [poissonTail_succ a i]

lemma Band.tail_shift (h : Band a b K) {i : ℕ} (hi : K ≤ i) :
    (b-1) * mass a (i+1) ≤
      poissonTail (a+b) (i+2) - poissonTail a (i+1) := by
  have p := secant_slope_positive h.pa h.pb (show cutoff a b < i+1 by rw [← h.cutoff_eq]; omega)
  have g := tail_secant h.pa h.pb (i+1)
  have t := mul_nonneg (mul_nonneg (by positivity : 0 ≤ b^2/2) p.le)
    (mass_nonneg h.pa.le (i+1))
  linarith [poissonTail_succ a (i+1)]

namespace TailData
variable (h : TailData a b K R M)
include h

lemma high_cost : poissonTail b (M+1) ≤ mass a R := by
  have k : poissonTail b (M+1) ≤ poissonTail a (R+M+1) := by
    apply (mass_tail_summable b (M+1)).tsum_le_tsum _ (mass_tail_summable a (R+M+1))
    intro j
    have v : mass b 0 ≤ 1 := by rw [mass_eq,expTerm_zero]; linarith [h.zero_bounds.2]
    have w := h.fits (j+(M+1)) (by omega)
    rw [show R+(j+(M+1))=j+(R+M+1) by omega] at w
    exact w.trans (mul_le_of_le_one_left (mass_nonneg h.pa.le _) v)
  have g := tail_geom h.pa (r := 1/2) (i := R) (by norm_num) (by norm_num)
    (by linarith [h.rlo,h.pa])
  norm_num at g
  linarith [poissonTail_succ a R,
    poissonTail_antitone h.pa.le (show R+1 ≤ R+M+1 by omega)]

lemma row_initial (hi : i ≤ K) :
    rows a b K R M i = poissonTail (a+b) (K+2) - poissonTail b (M+1) := by
  rw [rows,rawA,ite_eq_left hi,foldTail,ite_eq_left (show i ≤ R by have := h.Klt; omega),
    one_mul]

lemma row_tail (hi : R < i) :
    rows a b K R M i = poissonTail a i * (1-poissonTail b (M+1)) := by
  rw [rows,rawA,ite_eq_right (show ¬ i ≤ K by have := h.Klt; omega),
    foldTail,ite_eq_right hi.not_ge]
  ring

omit h in
lemma row_mid (hi : K < i) (hr : i ≤ R) :
    rows a b K R M i = poissonTail a i - poissonTail b (M+1) := by
  rw [rows,rawA,ite_eq_right hi.not_ge,foldTail,ite_eq_left hr,one_mul]

lemma row_nonneg (i : ℕ) : 0 ≤ rows a b K R M i := by
  rcases le_or_gt i K with e|e
  · rw [h.row_initial e,← h.total_initial (show 0 ≤ K+2 by omega)]
    exact h.total_nonneg 0
  rcases le_or_gt i R with w|w
  · rw [row_mid (K := K) (R := R) e w]
    have p := (poissonTail_antitone h.pa.le w)
    rw [poissonTail_succ a R] at p
    linarith [h.high_cost,poissonTail_nonneg h.pa.le (R+1)]
  rw [h.row_tail w]
  exact mul_nonneg (poissonTail_nonneg h.pa.le _)
    (sub_nonneg.mpr (poissonTail_le_one h.pb.le _))

lemma row_mono : Antitone (rows a b K R M) := by
  apply antitone_nat_of_succ_le
  intro i
  have k := h.Klt
  rcases lt_trichotomy i K with e|e|e
  · rw [h.row_initial (show i+1 ≤ K by omega),h.row_initial e.le]
  · subst i
    rw [h.row_initial le_rfl,row_mid (K := K) (R := R) (by omega) (by omega)]
    linarith [h.tail_shift (i := K) le_rfl,mul_nonneg
      (show 0 ≤ b-1 by linarith [h.low]) (mass_nonneg h.pa.le (K+1))]
  rcases lt_trichotomy i R with w|w|w
  · rw [row_mid (K := K) (R := R) (show K < i+1 by omega) (by omega),row_mid (K := K) (R := R) e w.le]
    linarith [poissonTail_antitone h.pa.le (Nat.le_succ i)]
  · subst i
    rw [h.row_tail (by omega),row_mid (K := K) (R := R) e le_rfl,poissonTail_succ a R]
    linarith [h.high_cost,mul_nonneg (poissonTail_nonneg h.pa.le (R+1))
      (poissonTail_nonneg h.pb.le (M+1))]
  rw [h.row_tail (show R < i+1 by omega),h.row_tail w]
  exact mul_le_mul_of_nonneg_right (poissonTail_antitone h.pa.le (Nat.le_succ _))
    (sub_nonneg.mpr (poissonTail_le_one h.pb.le _))

end TailData

end Closing
end FinitePoissonSplitting
