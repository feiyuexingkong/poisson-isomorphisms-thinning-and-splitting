module

public import DeficitBound

@[expose] public section

/-!
# The one-point criterion is strictly positive above the limiting threshold

The explicit large-rate bound here concerns the scalar criterion V alone.
No asymptotics or Gaussian approximation are used, even at the threshold.
-/
open Real Set
noncomputable section
namespace FinitePoissonSplitting

variable {a b t : ℝ}

theorem thresholdFn_large : 1/40 < thresholdFn (7/5) := by
  have h : exp (7/10) < 41/20 := by
    have p := exp_bound' (x := 7/10) (by norm_num) (by norm_num) (show 0 < 5 by norm_num)
    norm_num [Nat.factorial, Finset.sum_range_succ] at p
    linarith
  have p := pow_lt_pow_left₀ h (exp_pos _).le (show 2 ≠ 0 by norm_num)
  rw [sq (exp _), ← exp_add, show (7:ℝ)/10 + 7/10 = 7/5 by norm_num] at p
  apply lt_of_mul_lt_mul_right _ (exp_pos (7/5)).le
  rw [thresholdFn_sign]
  linarith

theorem V_beyond (ha : 40000 ≤ a) (hb : 7/5 ≤ b) : 0 < V a b := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  by_cases hu : 3 ≤ b
  · rw [V_large_small_side (by linarith) hu]
    positivity
  have s : (∑' j, deficit a b j) ≤ 1 * mass a (cutoff a b + 1) +
      max (2-b) 0 * poissonTail a (cutoff a b + 2) := by
    apply deficit_sum_bound pa pb
    intro i hi
    refine max_le ?_ ?_
    · linarith [delta_basic pa pb hi,
        mul_le_mul_of_nonneg_right (le_max_left (2-b) 0) (mass_nonneg pa.le (i+1))]
    · exact add_nonneg (mul_nonneg (by norm_num)
        (sub_nonneg.mpr (above_mode pa (cutoff_ge pa pb hi))))
        (mul_nonneg (le_max_right _ _) (mass_nonneg pa.le _))
  have hk : a < ((cutoff a b + 1 : ℕ):ℝ) := cutoff_ge pa pb (by omega)
  have c := (poissonTail_rate_mono (cutoff a b+2) pa.le hk.le).trans
    (poissonTail_upper_half (pa.trans hk))
  have mc := mass_uniform_bound (k := cutoff a b + 1) pa
    (show 0 < ((200 : ℕ):ℝ) by norm_num) (by norm_num; push_cast at hk; linarith)
  have h1 : exp 1 ≤ 4 := by
    have g := exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) = 1/2 + 1/2 by norm_num, exp_add]
    nlinarith [exp_pos (1/2)]
  have w := thresholdFn_large.trans_le (thresholdFn_strictMono.monotone hb)
  unfold thresholdFn at w
  norm_num at mc
  rw [V, sub_pos]
  rcases le_total b 2 with h|h
  · rw [max_eq_left (by linarith : 0 ≤ 2-b)] at s
    linarith [mul_le_mul_of_nonneg_left c (show 0 ≤ 2-b by linarith)]
  · rw [max_eq_right (by linarith : 2-b ≤ 0)] at s
    have g : 1/64 ≤ exp (-b) := by
      rw [exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le (exp_pos b)
      refine (exp_le_exp.mpr (show b ≤ 3 by linarith)).trans ?_
      have p := pow_le_pow_left₀ (exp_pos 1).le h1 3
      rw [← exp_natCast_mul] at p
      norm_num at p
      exact p
    linarith [mul_le_mul h g (by norm_num) pb.le]

theorem cost_window (ha : 40000 ≤ a) (hb : 1289/1000 ≤ b) (hu : b ≤ 7/5) :
    3*b/(4*a) * poissonTail a (cutoff a b + 2) ≤
      (1/20) * mass a (cutoff a b + 1) := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have hk : a < ((cutoff a b + 1 : ℕ):ℝ) := cutoff_ge pa pb (by omega)
  have u := (poissonTail_antitone pa.le (show cutoff a b+1 ≤ cutoff a b+2 by omega)).trans
    (poissonTail_window_bound pa hk.le)
  have p : √a ≥ 200 := by
    nlinarith [Real.sq_sqrt pa.le, Real.sqrt_nonneg a]
  have h : 3*b/(4*a) * (2 * √a + 1) ≤ 1/20 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt pa.le, mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg a),
      mul_nonneg (show 0 ≤ √a - 200 by linarith) (Real.sqrt_nonneg a)]
  refine (mul_le_mul_of_nonneg_left u (show 0 ≤ 3*b/(4*a) by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (mass_nonneg pa.le _)

theorem V_near_lower (ha : 40000 ≤ a) (hb : 1289/1000 ≤ b) (hu : b ≤ 7/5) :
    thresholdFn b + (1/20) * mass a (cutoff a b + 1) ≤ V a b := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  let k := cutoff a b + 1
  have hk : a + 3/5 < (k:ℝ) := by
    unfold k
    rw [Nat.cast_add_one]
    exact cutoff_margin (by linarith) hb
  have w := poissonTail_margin pa (show a < (k:ℝ) by linarith)
  have l : 3/5 * mass a k ≤ 1/2 - poissonTail a (k+1) := by
    have m := mul_le_mul_of_nonneg_right (show 3/5 ≤ (k:ℝ)-a by linarith)
      (mass_nonneg pa.le k)
    linarith
  have bnd := mul_le_mul (show 3/5 ≤ 2-b by linarith) l
    (mul_nonneg (by norm_num) (mass_nonneg pa.le _)) (by linarith)
  have r := cost_window ha hb hu
  have v := deficit_sum_bound pa pb
    (fun _ hi => deficit_refined (show 100 ≤ a by linarith) hb (by linarith) hi)
  change 3*b/(4*a) * poissonTail a (k+1) ≤ 1/20 * mass a k at r
  change (∑' j, deficit a b j) ≤ 1/4 * mass a k +
    (2-b+3*b/(4*a))*poissonTail a (k+1) at v
  change b/2 + b*exp (-b) - 1 + 1/20 * mass a k ≤ b*exp (-b) - ∑' j, deficit a b j
  linarith [mass_nonneg pa.le k]

/-- Uniform positivity of the *scalar criterion*, including b = b₀. -/
theorem ThresholdRoot.criterion_positive (p : ThresholdRoot t) (ha : 40000 ≤ a)
    (hb : t ≤ b) : 0 < V a b := by
  rcases le_total (7/5) b with g|g
  · exact V_beyond ha g
  have h := thresholdFn_strictMono.monotone hb
  rw [p.zero] at h
  exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos h
    (mul_pos (by norm_num) (mass_pos (by linarith : 0 < a) _)))
    (V_near_lower ha (p.bounds.1.le.trans hb) g)

end FinitePoissonSplitting
