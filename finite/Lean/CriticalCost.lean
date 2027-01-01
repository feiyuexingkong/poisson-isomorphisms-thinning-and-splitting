module

public import CriticalAxes
public import RatioGap

@[expose] public section

/-! # Count domination and small probabilities of failure on long rows -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


open Roles
variable {a b u v : ℝ} {K R M i : ℕ}

namespace Band
variable (h : Band a b K)
include h

lemma input_pos (i : ℕ) : 0 < mass (a+b) i := mass_pos (add_pos h.pa h.pb) _

lemma dominates (hi : i ≤ K) : mass (a+b) i ≤ mass a i := by
  have z : 0 < log (1+b/a) := log_pos (by linarith [div_pos h.pb h.pa])
  have e : (i:ℝ) ≤ b/log (1+b/a) :=
    (Nat.cast_le.mpr hi).trans (by rw [h.cutoff_eq]; exact Nat.floor_le (div_pos h.pb z).le)
  rw [mass_ratio h.pa h.pb.le]
  exact mul_le_of_le_one_left (mass_nonneg h.pa.le _)
    (exp_le_one_iff.mpr (sub_nonpos.mpr ((le_div_iff₀ z).mp e)))

lemma strict_before (hi : i < K) :
    (1+4*(1/(4*a))) * mass (a+b) i ≤ mass a i := by
  have p := h.pa
  have e := mul_le_mul_of_nonneg_left (h.dominates (show i+1 ≤ K by omega))
    (by positivity : 0 ≤ (i:ℝ)+1)
  rw [mass_succ,mass_succ] at e
  have r : 1+4*(1/(4*a)) = (a+1)/a := by field_simp
  rw [r,div_mul_eq_mul_div,div_le_iff₀ p]
  nlinarith [h.low,h.input_pos i]

lemma small_price (hi : 0 < i) (hj : (i:ℝ) ≤ a/4) (u : ℝ) :
    Roles.price i (mass (a+b) i) (mass a i) u ≤ 10/11 := by
  have t := mul_le_mul_of_nonneg_left (Completion.low_ratio h.pa h.plo hj)
    (exp_pos (-(a+b))).le
  have z : exp (-(a+b))*exp b = exp (-a) := by rw [← exp_add];congr 1;ring
  rw [Completion.target,← mul_assoc,← mul_assoc,z] at t
  refine (Completion.small_price hi (h.input_pos _) ?_).2
  rw [mass_eq,mass_eq]
  linarith

lemma negligible (hi : a/4 ≤ i) (hl : 0 ≤ v) (hv : v ≤ 999/1000) :
    v^rounds i ≤ 1/(4*a) := by
  have p := h.pa
  have t : v ≤ exp (-(1/1000)) := by linarith [add_one_le_exp (-(1/1000))]
  have k : i ≤ 2*rounds i := by unfold rounds; omega
  have e : (i:ℝ) ≤ 2*rounds i := by exact_mod_cast k
  refine (pow_le_pow_left₀ hl t _).trans ?_
  rw [← exp_natCast_mul,mul_neg,exp_neg,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  refine le_trans ?_ ((Completion.exp_square (x := a/16000) (by positivity)).trans
    (exp_le_exp.mpr (by linarith)))
  nlinarith [mul_le_mul_of_nonneg_right h.large p.le]

end Band

namespace Ready
variable (h : Ready a b K R M)
include h

lemma retention (hi : a/4 ≤ i) (hj : i ≤ K) :
    table a b K R M i 0 / mass (a+b) i ≤ 999/1000 := by
  have n : 2 ≤ i := by
    have v : (2:ℝ) ≤ i := by linarith [h.large]
    exact_mod_cast v
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le n
  rw [Nat.add_comm 2] at hi hj ⊢
  have m : 1/20 * mass a (i+2) ≤ mass a i := by
    push_cast at hi
    have l : 1/4 * mass a (i+2) ≤ mass a (i+1) := by
      apply (mul_le_mul_iff_right₀ h.pa).mp
      have w := mass_succ a (i+1)
      push_cast at w
      linarith [mul_le_mul_of_nonneg_right hi (mass_nonneg h.pa.le (i+2))]
    have r : 1/5 * mass a (i+1) ≤ mass a i := by
      apply (mul_le_mul_iff_right₀ h.pa).mp
      linarith [mul_le_mul_of_nonneg_right (show a/5 ≤ (i:ℝ)+1 by linarith [h.large])
        (mass_nonneg h.pa.le (i+1)),mass_succ a i]
    linarith
  have g := h.second_lower (i := i) (by omega)
  have t := Roles.diag_ge (t := cut (table a b K R M)) (fun j k => by
    unfold cut;split
    · exact h.table_nonneg j k
    exact le_rfl) i 2
  have z : 0 < i := by
    have d : (0:ℝ) < i := by push_cast at hi;linarith [h.large]
    exact_mod_cast d
  rw [cut,ite_eq_left ⟨z,by decide⟩] at t
  have w := h.table_diag (i+2)
  rw [split_diag _ (by omega),rowEnd,colEnd] at w
  rw [div_le_iff₀ (h.input_pos _)]
  linarith [h.dominates hj,h.table_nonneg 0 (i+2),h.input_pos (i+2)]

end Ready

end Closing
end FinitePoissonSplitting
