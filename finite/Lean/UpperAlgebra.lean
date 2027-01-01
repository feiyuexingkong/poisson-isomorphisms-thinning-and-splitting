module

public import EqualBoundary

@[expose] public section

/-!
# The upper diagonal interval, estimates on the four-by-four corner

The quantities below are unnormalized masses. The upper and lower
estimates on the exponential suffice on the entire closed interval.
-/
open Real
noncomputable section
namespace FinitePoissonSplitting
namespace Upper

def x (c : ℝ) := c^2/2
def z (c : ℝ) := c^3/6
def w (c : ℝ) := c^4/24
def v (c : ℝ) := exp c - 1
def u (c : ℝ) := v c - 2*c
def alpha (c : ℝ) := 4*x c - u c
def beta (c : ℝ) := 8*z c - v c
def q12 (c : ℝ) := 5*z c - v c - c + 19/4*w c
def q13 (c : ℝ) := w c/4
def q21 (c : ℝ) := c + 3*z c - 19/4*w c
def q22 (c : ℝ) := x c^2 + v c - 2*z c
def q23 (c : ℝ) := (c+x c+1)*z c - v c - w c/4
def q31 (c : ℝ) := 2*(c+1)*z c - v c + 7/4*w c
def q32 (c : ℝ) := (x c-c-1)*z c + v c - 7/4*w c

structure Range (c : ℝ) : Prop where
  low : log 8 ≤ c
  high : c ≤ 3

variable {c : ℝ}

theorem log8_lb : 207/100 ≤ log 8 := by
  have h := exp_bound' (x := 69/100) (by norm_num) (by norm_num) (show 0 < 8 by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have e : 69/100 ≤ log 2 := exp_le_exp.mp (by rw [exp_log (by norm_num)]; linarith)
  rw [log_eight_eq]
  linarith

theorem Range.lo (h : Range c) : 207/100 ≤ c := log8_lb.trans h.low
theorem Range.two (h : Range c) : 2 ≤ c := by linarith [h.lo]
theorem Range.pos (h : Range c) : 0 < c := by linarith [h.lo]
theorem Range.y (h : Range c) : 8 ≤ exp c := by
  have w := exp_le_exp.mpr h.low
  rwa [exp_log (by norm_num)] at w

theorem Range.v_upper (h : Range c) : v c ≤ 32/5 + 64/5*(c-2) := by
  have t : exp 1 ≤ 2719/1000 := by
    have e := exp_bound' (x := 1) (by norm_num) (by norm_num) (show 0 < 9 by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at e
    linarith
  have e2 : exp 2 ≤ 37/5 := by
    have e := pow_le_pow_left₀ (exp_pos _).le t 2
    rw [← exp_natCast_mul] at e
    norm_num at e
    linarith
  have e3 : exp 3 ≤ 101/5 := by
    have e := pow_le_pow_left₀ (exp_pos _).le t 3
    rw [← exp_natCast_mul] at e
    norm_num at e
    linarith
  have m := sub_nonneg.mpr h.high
  have n := sub_nonneg.mpr h.two
  have d := strictConvexOn_exp.convexOn.2 (Set.mem_univ 2) (Set.mem_univ 3) m n
    (show 3-c+(c-2) = 1 by ring)
  simp only [smul_eq_mul,show (3-c)*2+(c-2)*3 = c by ring] at d
  unfold v
  linarith [mul_le_mul_of_nonneg_left e2 m,mul_le_mul_of_nonneg_left e3 n]

theorem Range.v_lower (h : Range c) : c+x c+z c+w c ≤ v c := by
  have q := (expTerm_summable c).sum_le_tsum (Finset.range 5)
    (fun _ _ => expTerm_nonneg h.pos.le _)
  rw [(expTerm_hasSum c).tsum_eq] at q
  norm_num [Finset.sum_range_succ,expTerm,Nat.factorial] at q
  unfold v x z w
  linarith

theorem Range.x_lower (h : Range c) : c ≤ x c := by
  unfold x
  nlinarith [h.two]

theorem Range.z_lower (h : Range c) : 7/5 ≤ z c := by
  unfold z
  linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 207/100) h.lo 3]

theorem Range.w_pos (h : Range c) : 0 < w c := by
  have p := h.pos
  unfold w
  positivity

theorem Range.vz (h : Range c) : 19/6*z c ≤ v c := by
  have l := h.v_lower
  unfold x z w at l
  unfold z
  have p := h.pos
  have r := h.high
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le r 2) p.le,
    mul_le_mul_of_nonneg_left r (sq_nonneg c),
    mul_le_mul_of_nonneg_left h.two (pow_nonneg p.le 3)]

theorem Range.u_pos (h : Range c) : 0 < u c := by
  unfold u v
  linarith [h.y,h.high]

theorem Range.alpha_pos (h : Range c) : 0 < alpha c := by
  unfold alpha x u
  nlinarith [h.v_upper,sq_nonneg (c-27/10)]

theorem Range.beta_pos (h : Range c) : 0 < beta c := by
  have e : 32/5 + 64/5*(c-2) < 8*z c := by
    obtain ⟨t,ht,et⟩ := exists_nonneg_add_of_le h.lo
    rw [z,← et,← sub_pos]
    ring_nf
    positivity
  unfold beta
  linarith [h.v_upper]

theorem Range.q12_pos (h : Range c) : 0 < q12 c := by
  have e : 0 < 5*z c - (32/5 + 64/5*(c-2)) - c + 19/4*w c := by
    obtain ⟨t,ht,et⟩ := exists_nonneg_add_of_le h.lo
    rw [z,w,← et]
    ring_nf
    positivity
  unfold q12
  linarith [h.v_upper]

theorem Range.q21_pos (h : Range c) : 0 < q21 c := by
  have p := h.pos
  unfold q21 z w
  linarith [mul_le_mul_of_nonneg_left h.high (pow_nonneg p.le 3),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le h.high 2) p.le]

theorem Range.q22_space (h : Range c) : alpha c ≤ q22 c := by
  have t : 2 ≤ x c := h.two.trans h.x_lower
  unfold q22 alpha u
  nlinarith [h.v_lower,h.w_pos]

theorem Range.q23_pos (h : Range c) : 0 < q23 c := by
  have e : 0 < (c+x c+1)*z c - (32/5+64/5*(c-2)) - w c/4 := by
    obtain ⟨t,ht,et⟩ := exists_nonneg_add_of_le h.lo
    rw [z,x,w,← et]
    ring_nf
    positivity
  unfold q23
  linarith [h.v_upper]

theorem Range.q31_pos (h : Range c) : 0 < q31 c := by
  have e : 0 < 2*(c+1)*z c - (32/5+64/5*(c-2)) + 7/4*w c := by
    obtain ⟨t,ht,et⟩ := exists_nonneg_add_of_le h.lo
    rw [z,w,← et]
    ring_nf
    positivity
  unfold q31
  linarith [h.v_upper]

theorem Range.q32_pos (h : Range c) : 0 < q32 c := by
  have e := mul_le_mul_of_nonneg_right h.x_lower (by linarith [h.z_lower] : 0 ≤ z c)
  have t : w c ≤ (3:ℝ)^4 / 24 := by
    unfold w
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h.pos.le h.high _) (by norm_num)
  unfold q32
  linarith [h.v_lower,h.two,h.x_lower]

theorem Range.v_space (h : Range c) : 3*z c ≤ exp c * z c - v c := by
  have p : 0 ≤ z c - 1 := by linarith [h.z_lower]
  unfold v
  linarith [mul_le_mul_of_nonneg_right h.y p,h.z_lower]

theorem Range.q13_space (h : Range c) :
    4*x c + 8/3*q13 c ≤ expTerm (c+c) 4 := by
  norm_num [x,q13,w,expTerm,Nat.factorial]
  have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h.two 2)
    (sq_nonneg c)
  linarith [sq_nonneg c]

theorem Range.q23_space (h : Range c) : 8/3*q23 c ≤ expTerm (c+c) 5 := by
  have m : (c+x c+1) - 19/6 ≤ 3/5*c^2 := by
    unfold x
    nlinarith [h.high,sq_nonneg (c-3)]
  have d := mul_le_mul_of_nonneg_right m (by linarith [h.z_lower] : 0 ≤ z c)
  have e : expTerm (c+c) 5 = 8/3 * (3/5*c^2*z c) := by
    norm_num [expTerm,Nat.factorial,z]
    ring
  rw [e,q23]
  linarith [h.vz,h.w_pos]

end Upper
end FinitePoissonSplitting
