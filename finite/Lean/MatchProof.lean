module

public import MatchedRows

@[expose] public section

/-! # One-point and two-point stochastic inequalities -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b : ℝ} {K R M i n : ℕ}

namespace TailData
variable (h : TailData a b K R M)
include h

omit h in
lemma total_mid (l : K+2 ≤ n) (r : n ≤ R+M+1) :
    totals a b K R M n = poissonTail (a+b) n - poissonTail b (M+1) := by
  rw [totals,rawB,max_eq_right l,bankTail_small a b r]

lemma late_pos (hi : R ≤ i) :
    poissonTail a i ≤ mass b 3 * mass a (i+2-3) := by
  have p := h.pa
  have y : 40*a ≤ (i:ℝ) := h.rlo.trans (Nat.cast_le.mpr hi)
  have f := tail_geom (i := i) p (r := 1/2) (by norm_num) (by norm_num) (by linarith)
  norm_num at f
  cases i with
  | zero => simp at y; linarith
  | succ i =>
    rw [show i.succ+2-3=i by omega]
    push_cast at y
    have q : 40*mass a (i+1) ≤ mass a i := by
      apply (mul_le_mul_iff_right₀ p).mp
      linarith [mass_succ a i,mul_le_mul_of_nonneg_right y (mass_nonneg p.le (i+1))]
    linarith [mul_le_mul_of_nonneg_right h.third.1 (mass_nonneg p.le i),
      mass_nonneg p.le i]

lemma total_late (hi : R ≤ i) :
    poissonTail a i ≤ totals a b K R M (i+2) := by
  have d := h.Klt
  linarith [h.late_pos hi,h.totals_drop (show K+2 ≤ i+2 by omega),h.total_nonneg (i+2+1)]

lemma row_under (hi : K < i) : rows a b K R M i ≤ poissonTail a i := by
  rw [rows,rawA,ite_eq_right hi.not_ge]
  exact sub_le_self _ (mul_nonneg (fold_pos h.pa.le _ _) (poissonTail_nonneg h.pb.le _))

lemma delta_late (hi : R ≤ i) : 0 ≤ delta a b i :=
  sub_nonneg.mpr ((h.total_late hi).trans (h.total_upper _))

lemma couple : Coupled (rows a b K R M) (totals a b K R M) := by
  refine ⟨?_,h.row_mono,h.total_mono,h.row_nonneg,h.total_decay,?_⟩
  · rw [h.row_initial (Nat.zero_le _),h.total_initial (Nat.zero_le _)]
  intro i
  rcases le_or_gt i K with e|e
  · rw [h.row_initial e,h.total_initial (show i+1 ≤ K+2 by omega)]
  rcases le_or_gt i R with f|f
  · rw [row_mid e f,total_mid (K := K) (R := R) (M := M) (n := i+1) (by omega) (by omega)]
    have y := h.tail_shift (i := i-1) (by omega)
    rw [show i-1+2 = i+1 by omega,show i-1+1=i by omega] at y
    linarith [mul_nonneg (show 0 ≤ b-1 by linarith [h.low]) (mass_nonneg h.pa.le i)]
  exact (h.row_under e).trans ((h.total_late f.le).trans (h.total_mono (by omega)))

lemma match_single (hi : K < i) :
    join (rows a b K R M) (totals a b K R M) i 1 = max (-delta a b i) 0 := by
  rw [h.couple.singleton]
  rcases lt_or_ge i R with e|e
  · rw [row_mid hi e.le,total_mid (K := K) (R := R) (M := M) (n := i+2)
      (by omega) (by omega),delta,sub_sub_sub_cancel_right,neg_sub]
  rw [max_eq_right (neg_nonpos.mpr (h.delta_late e)),max_eq_right
    (sub_nonpos.mpr ((h.row_under hi).trans (h.total_late e)))]

end TailData

end Closing
end FinitePoissonSplitting
