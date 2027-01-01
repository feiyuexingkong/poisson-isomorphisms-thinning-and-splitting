module

public import LowerBounds
public import LowerBudget

@[expose] public section

/-!
# The diagonal satisfies every strict inequality in the construction

The three capacity inequalities are affine in exp c. After insertion
of either linear bound, each difference has positive coefficients
as a polynomial in c - 693/500.
-/
open Real
noncomputable section
namespace FinitePoissonSplitting
namespace Lower

def room (c y T P : ℝ) :=
  (y*x c - 4*z c - (y-1) + c)*P - (y*x c - 4*z c)*T

namespace Segment

variable {c : ℝ} (h : Segment c)
include h

lemma capacity {T P : ℝ} (l : 0 < room c (4*c-8/5) T P)
    (r : 0 < room c (4+5*(c-693/500)) T P) :
    W c * T < highA c c * P := by
  rw [highA_eq,W,q,v]
  unfold room at l r
  rcases le_total 0 ((x c-1)*P-x c*T) with e|e
  · linarith [mul_le_mul_of_nonneg_right (exp_low (c := c)) e]
  · linarith [mul_le_mul_of_nonpos_right h.exp_high e]

set_option maxHeartbeats 750000 in
theorem budgetW : Budget c c (W c) (highA c c) := by
  obtain ⟨t,ht,e⟩ := exists_nonneg_add_of_le h.lo
  rw [← e]
  refine ⟨?_,?_,?_⟩
  all_goals
    have k : Segment (693/500+t) := e.symm ▸ h
    apply k.capacity
    all_goals
      norm_num [room,m23,m24,delta,x,z,w,expTerm,Nat.factorial]
      rw [← sub_pos]
      ring_nf
      positivity

lemma budget_le {s : ℝ} (l : s ≤ W c) : Budget c c s (highA c c) := by
  obtain ⟨a,b,e⟩ := h.budgetW
  obtain ⟨r,t⟩ := m_pos h.low h.pos h.up h.dpos
  have q : 0 < x c := by unfold x; have := h.pos; positivity
  exact ⟨(mul_le_mul_of_nonneg_right l r.le).trans_lt a,
    (mul_le_mul_of_nonneg_right l t.le).trans_lt b,
    (mul_le_mul_of_nonneg_right l (mul_pos q (expTerm_pos h.pos 5)).le).trans_lt e⟩

lemma lower_A : probA c c * N c c < slack c c + remB c c := by
  rw [h.rem_eq]
  linarith [mul_lt_mul_of_pos_right h.first h.Npos,h.nonneg]

lemma upper_A : slack c c + remB c c < (probA c c + 2*probB c c)*N c c := by
  have s : slack c c < N c c / 2 := by
    have d : exp c - 4 < 4*c/3 := by linarith [h.exp_high,h.hi]
    rw [slack,q,p_twice,N_eight,x,z]
    linarith [mul_lt_mul_of_pos_right d (sq_pos_of_pos h.pos)]
  rw [h.rem_eq]
  linarith [mul_lt_mul_of_pos_right (show 1 < probA c c+2*probB c c by
    linarith [h.mid,h.firstpos]) h.Npos]

lemma lower_R : (1+probA c c-probB c c)*N c c < q c c + remB c c := by
  have t := h.W_pos
  rw [W] at t
  have v : N c c / 2 < q c c := by rw [N_eight]; linarith
  rw [h.rem_eq]
  linarith [mul_lt_mul_of_pos_right (show 1+probA c c-probB c c < 1 by
    linarith [h.first,h.mid]) h.Npos]

lemma upper_R : q c c + remB c c < (1+probA c c+probB c c)*N c c := by
  have m := h.pos
  have e : 0 < 4*c^2 - 8*c - 8 + (8-3*c)*exp c := by
    linarith [mul_le_mul_of_nonneg_left h.four (show 0 ≤ 8-3*c by linarith [h.up]),
      mul_pos (show 0 < 2-c by linarith [h.up]) (show 0 < 3-c by linarith [h.up])]
  have pp := h.ppos
  rw [h.rem_eq]
  apply lt_of_mul_lt_mul_left _ pp.le
  rw [mul_add,← mul_assoc (p c c) _ (N c c),mul_add,mul_add,mul_one,probA,probB,
    mul_div_cancel₀ _ pp.ne',mul_div_cancel₀ _ pp.ne',q,N_eight,p_twice,x,z,u,v]
  linarith [mul_pos (pow_pos m 3) e]

theorem openData : OpenData c c where
  al := h.low
  bl := h.low
  au := h.up
  bu := h.up
  pa := h.upos
  pb := h.vpos
  d := h.dpos
  zz := h.z_space
  one := h.m14_pos
  four := h.m14_pos
  ab := h.m12_pos
  ba := h.m21_pos
  la := h.high_pos
  lb := by rw [high_eq]; exact h.high_pos
  pl := h.pl
  pu := h.pu
  pr := h.priceB_pos
  ar := h.priceA_lt.trans (sub_lt_self _ (mul_pos (by norm_num) h.zpos))
  br := by rw [h.rem_eq]; exact half_pos h.Npos
  qa := h.lower_A
  ua := h.upper_A
  qr := h.lower_R
  ur := h.upper_R
  ca := h.budget_le h.priceA_lt.le
  cb := by
    rw [high_eq]
    exact h.budget_le (by rw [h.W_eq]; exact sub_le_self _ h.plain)

theorem range : Range c c := ⟨h.openData,h.nonneg,h.nonneg,h.spare_nonneg⟩

end Segment
end Lower
end FinitePoissonSplitting
