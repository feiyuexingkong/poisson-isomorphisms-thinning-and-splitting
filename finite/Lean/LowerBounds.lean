module

public import LowerData

@[expose] public section

/-! # Bounds along the whole closed lower diagonal segment -/
open Real
noncomputable section
namespace FinitePoissonSplitting
namespace Lower

structure Segment (c : ℝ) : Prop where
  lo : 693/500 ≤ c
  hi : c < 9/5
  four : 4 ≤ exp c
  cap : exp c ≤ 1+c+c^2

variable {c r : ℝ}

lemma exp_bounds : 151/25 < exp (9/5) ∧ exp (9/5) ≤ 607/100 := by
  have e := abs_le.mp (exp_bound (x := 9/10) (by norm_num) (show 0 < 9 by norm_num))
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  have l : 2459/1000 < exp (9/10) := by linarith
  have u : exp (9/10) < 246/100 := by linarith
  rw [show (9:ℝ)/5 = 9/10+9/10 by norm_num,exp_add]
  constructor <;> nlinarith

lemma log4_lb : 693/500 ≤ log 4 := by
  have h := exp_bound' (x := 693/1000) (by norm_num) (by norm_num) (show 0 < 9 by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have e : 693/1000 ≤ log 2 := exp_le_exp.mp (by rw [exp_log (by norm_num)]; linarith)
  rw [log_four_eq]
  linarith

theorem segment (t : DiagonalRoot r) (l : log 4 ≤ c) (u : c ≤ r) : Segment c := by
  have p := log4_lb.trans l
  have h : r < 9/5 := lt_of_not_ge fun e =>
    (show ¬ exp (9/5) ≤ 1+9/5+(9/5)^2 by linarith [exp_bounds.1])
      ((t.test (by norm_num)).mpr e)
  refine ⟨p,u.trans_lt h,?_,(t.test (by linarith)).mpr u⟩
  exact (log_le_iff_le_exp (by norm_num)).mp l

lemma p_twice (c : ℝ) : p c c = 2*c^2 := by unfold p x; ring
lemma N_eight (c : ℝ) : N c c = 8*z c := by unfold N z; ring
lemma m12_eq (c : ℝ) : m12 c c = 4*z c - c := by unfold m12 tail4 x z; ring
lemma m21_eq (c : ℝ) : m21 c c = 4*z c + c := by unfold m21 tail4 x z; ring
lemma high_eq (c : ℝ) : highB c c = highA c c := by
  rw [highA,highB,u,m12_eq,m21_eq]
  ring

def W (c : ℝ) := q c c - 4*z c
lemma highA_eq (c : ℝ) : highA c c = W c - v c + c := by
  rw [highA,m21_eq,u,W]
  ring

namespace Segment
variable (h : Segment c)
include h

lemma low : 4/3 < c := by linarith [h.lo]
lemma pos : 0 < c := by linarith [h.lo]
lemma up : c < 2 := by linarith [h.hi]
lemma zpos : 0 < z c := by have := h.pos; unfold z; positivity
lemma ppos : 0 < p c c := by rw [p_twice]; have := h.pos; positivity
lemma Npos : 0 < N c c := by rw [N_eight]; exact mul_pos (by norm_num) h.zpos
lemma vpos : 0 < v c := by unfold v; linarith [h.four]
omit h in
lemma exp_low : 4*c-8/5 ≤ exp c := by
  have t := add_one_le_exp (c-log 4)
  rw [exp_sub,exp_log (by norm_num),log_four_eq] at t
  linarith [log_two_bracket.2]

lemma exp_high : exp c ≤ 4+5*(c-693/500) := by
  have i := exp_le_exp.mpr log4_lb
  rw [exp_log (by norm_num)] at i
  let s := (c-693/500)*(500/207)
  have a : 0 ≤ s := by unfold s; linarith [h.lo]
  have b : 0 ≤ 1-s := by unfold s; linarith [h.hi]
  have t := strictConvexOn_exp.convexOn.2 (Set.mem_univ (693/500)) (Set.mem_univ (9/5)) b a
    (show 1-s+s = 1 by ring)
  simp only [smul_eq_mul,show (1-s)*(693/500)+s*(9/5) = c by unfold s; ring] at t
  have u := mul_le_mul_of_nonneg_left i b
  have w := mul_le_mul_of_nonneg_left exp_bounds.2 a
  unfold s at t u w
  linarith

lemma upos : 0 < u c c := by unfold u v; linarith [(exp_low (c := c)),h.lo]

lemma nonneg : 0 ≤ slack c c := by
  rw [slack,q,p_twice,x]
  linarith [mul_le_mul_of_nonneg_right h.four (sq_nonneg c)]

lemma spare_nonneg : 0 ≤ spare c c := by
  rw [spare,p_twice,u,v]
  linarith [h.cap]

lemma mid : 1/2 < probB c c := by
  rw [probB,lt_div_iff₀ h.ppos,p_twice]
  have e := h.upos
  unfold u at e
  nlinarith [h.pos,h.up]

lemma midpos : 0 < probB c c := by linarith [h.mid]
lemma firstpos : 0 < probA c c := div_pos h.upos h.ppos
lemma bound : probA c c + probB c c ≤ 1 := by
  rw [probA,probB,← add_div,div_le_iff₀ h.ppos]
  have e := h.spare_nonneg
  unfold spare at e
  linarith

lemma first : probA c c < 1/2 := by linarith [h.bound,h.mid]
lemma midlt : probB c c < 1 := by linarith [h.bound,h.firstpos]

lemma prob_gap : c * (probB c c - probA c c) = 1 := by
  have m := h.pos
  rw [probA,probB,p_twice,u]
  field_simp
  ring

lemma dpos : 0 < delta c c := by
  unfold delta x z
  linarith [mul_pos (pow_pos h.pos 3) (sub_pos.mpr h.low)]

lemma z_space : delta c c < z c * z c := by
  have q : 0 < c^3 - 9*c + 12 := by
    have t := mul_nonneg (show 0 ≤ c+7/2 by linarith [h.pos]) (sq_nonneg (c-7/4))
    linarith [h.lo]
  unfold delta x z
  linarith [mul_pos q (pow_pos h.pos 3)]

lemma m14_pos : 0 < m14 c c := by
  have t := mul_lt_mul_of_pos_right h.up (pow_pos h.pos 3)
  unfold m14 w delta x z
  linarith [expTerm_pos h.pos 5,pow_pos h.pos 5,pow_pos h.pos 3]

lemma m12_pos : 0 < m12 c c := by
  have m := mul_lt_mul_of_pos_left (show 3/2 < c^2 by nlinarith [h.lo]) h.pos
  rw [m12_eq,z]
  linarith

lemma m21_pos : 0 < m21 c c := by rw [m21_eq]; linarith [h.zpos,h.pos]

lemma pl : 0 < portionB c := by
  rw [portionB,sub_pos,div_lt_iff₀ (mul_pos (by norm_num) h.vpos)]
  unfold v
  linarith [h.up,h.four]

lemma pu : portionB c < 1 := sub_lt_self _ (div_pos (mul_pos (by norm_num) h.pos)
  (mul_pos (by norm_num) h.vpos))

lemma plain : 0 ≤ plainB c c := mul_nonneg h.pl.le h.nonneg

lemma W_room : slack c c < W c := by
  rw [W,slack,p_twice,z]
  linarith [mul_lt_mul_of_pos_right h.up (sq_pos_of_pos h.pos),sq_pos_of_pos h.pos]

lemma W_pos : 0 < W c := h.nonneg.trans_lt h.W_room

lemma W_eq : priceB c c = W c - plainB c c := by
  have p := h.pos
  have v₀ := h.vpos
  rw [priceB,div_eq_iff (sub_pos.mpr h.midlt).ne',high_eq,highA_eq,
    probB,W,q,plainB,portionB,slack,q,p_twice,x,z]
  have e : exp c = v c + 1 := by unfold v; ring
  rw [e]
  field_simp
  ring

lemma rem_eq : remB c c = N c c / 2 := by
  rw [remB,h.W_eq,W,N_eight]
  ring

lemma priceB_pos : 0 < priceB c c := by
  rw [h.W_eq]
  exact sub_pos.mpr ((mul_le_of_le_one_left h.nonneg h.pu.le).trans_lt h.W_room)

lemma high_pos : 0 < highA c c := by
  have u := h.priceB_pos
  rw [priceB,lt_div_iff₀ (sub_pos.mpr h.midlt),high_eq] at u
  linarith [h.plain]

lemma high_half : 2*highA c c < W c := by
  have l := mul_le_mul_of_nonpos_right (exp_low (c := c))
    (show c^2/2-2 ≤ 0 by nlinarith [h.up,h.pos])
  have d : (4*c-8/5)*(c^2/2-2) + 2 + 2*c - 2*c^3/3 < 0 := by
    let t := 9/5-c
    have p : 0 ≤ t := sub_nonneg.mpr h.hi.le
    have s : t ≤ 1/2 := by unfold t; linarith [h.lo]
    have t₂ := mul_le_mul_of_nonneg_left s p
    have t₃ := pow_nonneg p 3
    rw [show c = 9/5-t by unfold t; ring]
    linarith
  rw [highA_eq,W,q,x,z,v]
  linarith

lemma priceA_lt : priceA c c < W c := by
  rw [priceA,div_lt_iff₀ h.midpos]
  linarith [h.high_half,mul_lt_mul_of_pos_left h.mid h.W_pos]

end Segment
end Lower
end FinitePoissonSplitting
