module

public import ColumnReach

@[expose] public section

/-! # An upper bound on every unreserved column and a finite support cutoff -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b : ℝ} {K R M i j : ℕ}

lemma geometric_decrease {c : ℝ} (hc : 0 < c) (hi : c ≤ 19/20*((i:ℝ)+1)) (n : ℕ) :
    mass c (i+n) ≤ exp (-(1/20) * n) * mass c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have x : mass c (i+n+1) ≤ 19/20 * mass c (i+n) := by
      apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((i+n:ℕ):ℝ)+1)).mp
      rw [mass_succ]
      have y : c ≤ 19/20*(((i+n:ℕ):ℝ)+1) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [mul_le_mul_of_nonneg_right y (mass_nonneg hc.le (i+n))]
    rw [Nat.cast_add_one,mul_add,mul_one,exp_add,mul_comm (exp (_*_)),mul_assoc]
    exact x.trans (mul_le_mul (by linarith [add_one_le_exp (-(1/20))]) ih
      (mass_nonneg hc.le _) (exp_pos _).le)

namespace TailData
variable (h : TailData a b K R M)
include h

lemma reach (u : 0 < join (rows a b K R M) (totals a b K R M) i j)
    (hj : 10000000 ≤ j) : 1000*a < (i:ℝ) := by
  obtain ⟨l,g⟩ := h.positive_join u
  have r := h.outside u (by omega)
  by_contra! x
  have m : a+b ≤ 19/20*(((i+1:ℕ):ℝ)+1) := by
    push_cast
    linarith [h.large,h.high]
  have p := add_pos h.pa h.pb
  have n : a+b ≤ 19/20*(((i+j:ℕ):ℝ)+1) := by
    push_cast at m ⊢
    linarith [show (10000000:ℝ) ≤ j by exact_mod_cast hj]
  have y := tail_geom p (r := 19/20) (by norm_num) (by norm_num) n
  norm_num at y
  have z := geometric_decrease p m (j-1)
  rw [show (i+1)+(j-1)=i+j by omega,mass_ratio h.pa h.pb.le (i+1),← mul_assoc,← exp_add] at z

  have f : ((i+1:ℕ):ℝ)*log (1+b/a) ≤ 2000 := by
    have d := log_le_sub_one_of_pos (show 0 < 1+b/a by linarith [div_pos h.pb h.pa])
    rw [add_sub_cancel_left] at d
    refine (mul_le_mul_of_nonneg_left d (show 0 ≤ ((i+1:ℕ):ℝ) by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ h.pa]
    push_cast
    nlinarith [h.high,h.large,Nat.cast_nonneg (α := ℝ) i]
  have t : exp (-(1/20)*((j-1:ℕ):ℝ)+(((i+1:ℕ):ℝ)*log (1+b/a)-b)) ≤ 1/100 := by
    have w : (9999999:ℝ) ≤ ((j-1:ℕ):ℝ) := by exact_mod_cast (show 9999999 ≤ j-1 by omega)
    refine (exp_le_exp.mpr (show _ ≤ -(100:ℝ) by linarith [h.pb])).trans ?_
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 100])
  have a1 := z.trans (mul_le_mul_of_nonneg_right t (mass_nonneg h.pa.le _))
  linarith [h.row_witness (show K < i+1 by omega),h.total_upper (i+j),mass_nonneg h.pa.le (i+1)]

lemma finite_columns (u : 0 < join (rows a b K R M) (totals a b K R M) i j) :
    j ≤ M := by
  by_contra! e
  have k := h.reach u (h.mlo.trans e.le)
  have n : R < i+1 := by
    have q : (R:ℝ) < i+1 := by linarith [h.rhi,h.pa]
    exact_mod_cast q
  obtain ⟨l,g⟩ := h.positive_join u
  have w := g.trans_le (h.total_mono (show i+1+M ≤ i+j by omega))
  rw [h.row_tail n,totals,rawB,max_eq_right (show K+2 ≤ i+1+M by have := h.Mthree;omega)] at w
  exact (bankTail_upper h.pa.le h.pb.le R M (i+1)).not_gt w

end TailData

end Closing
end FinitePoissonSplitting
