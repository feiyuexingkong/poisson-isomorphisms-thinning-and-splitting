module

public import TiltTable

@[expose] public section

/-! # Strict margins on the compact part of the upper interval -/
open Real
noncomputable section
namespace FinitePoissonSplitting
namespace Upper
variable {c : ℝ}

lemma Range.q22_strict (h : Range c) : alpha c < q22 c := by
  have t : 2 ≤ x c := h.two.trans h.x_lower
  unfold q22 alpha u
  nlinarith [h.v_lower,h.w_pos]

lemma Range.v_strict (h : Range c) : 3*z c < exp c * z c - v c := by
  have t : 7/5 < z c := by
    unfold z
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 207/100) h.lo 3]
  have p : 0 ≤ z c - 1 := by linarith
  unfold v
  linarith [mul_le_mul_of_nonneg_right h.y p]

lemma Range.q13_strict (h : Range c) :
    4*x c + 8/3*q13 c < expTerm (c+c) 4 := by
  norm_num [x,q13,w,expTerm,Nat.factorial]
  have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h.two 2)
    (sq_nonneg c)
  linarith [sq_pos_of_pos h.pos]

lemma Range.q23_strict (h : Range c) : 8/3*q23 c < expTerm (c+c) 5 := by
  have m : (c+x c+1) - 19/6 ≤ 3/5*c^2 := by
    unfold x
    nlinarith [h.high,sq_nonneg (c-3)]
  have d := mul_le_mul_of_nonneg_right m (by linarith [h.z_lower] : 0 ≤ z c)
  have e : expTerm (c+c) 5 = 8/3 * (3/5*c^2*z c) := by
    norm_num [expTerm,Nat.factorial,z]
    ring
  rw [e,q23]
  linarith [h.vz,h.w_pos]

lemma Range.q33_strict (h : Range c) :
    8/3 * (expTerm c 3 * expTerm c 3) < expTerm (c+c) 6 := by
  norm_num [expTerm,Nat.factorial]
  linarith [pow_pos h.pos 6]

end Upper
namespace Tilt
open Lower

variable {c : ℝ}

set_option maxHeartbeats 1200000 in
lemma same_values (c : ℝ) {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3) :
    table c c i j = Upper.lowEntry c i j := by
  interval_cases i <;> interval_cases j <;>
    norm_num [table,adjust,due,Upper.corner,Upper.lowEntry,t3,t4,t5,s,
      Upper.alpha,Upper.q12,Upper.q13,Upper.q21,Upper.q22,Upper.q23,Upper.q31,Upper.q32,
      Upper.u,Upper.x,Upper.z,Upper.w,Upper.v,tail4,tail3,u,x,z,w,v,expTerm,Nat.factorial] <;> ring

lemma positive_corner (h : Upper.Range c) (i j : Fin 3) :
    0 < table c c (i.val+1) (j.val+1) := by
  rw [same_values c (by omega) (by omega)]
  fin_cases i <;> fin_cases j
  · exact h.alpha_pos
  · exact h.q12_pos
  · exact div_pos h.w_pos (by norm_num)
  · exact h.q21_pos
  · exact h.alpha_pos.trans h.q22_strict
  · exact h.q23_pos
  · exact h.q31_pos
  · exact h.q32_pos
  · exact sq_pos_of_pos (show 0 < Upper.z c by linarith [h.z_lower])

lemma u_diag (c : ℝ) : u c c = Upper.u c := by
  rw [u,Upper.u]
  change v c - c - c = v c - 2*c
  ring

lemma p2_diag (c : ℝ) : P c c 2 = 4*Upper.x c := Upper.p_two c
lemma p3_diag (c : ℝ) : P c c 3 = 8*Upper.z c := Upper.p_three c

theorem segment (h : Upper.Range c) : OpenData c c where
  al := by linarith [h.lo]
  bl := by linarith [h.lo]
  au := by linarith [h.high]
  bu := by linarith [h.high]
  up := by rw [u_diag]; exact h.u_pos
  vp := by unfold v; linarith [h.y]
  um := by rw [u_diag,p2_diag]; exact sub_pos.mp h.alpha_pos
  vm := by rw [p3_diag]; exact sub_pos.mp h.beta_pos
  cells := positive_corner h
  pair := by
    rw [p2_diag,u_diag,same_values c (by decide) (by decide)]
    exact h.q22_strict
  triple := by
    rw [p3_diag]
    change 8*Upper.z c < 8/3 * (exp c * Upper.z c - Upper.v c)
    linarith [h.v_strict]
  four := by
    rw [p2_diag,same_values c (by decide) (by decide)]
    exact h.q13_strict
  five := by
    rw [same_values c (by decide) (by decide)]
    exact h.q23_strict
  six := h.q33_strict

end Tilt
end FinitePoissonSplitting
