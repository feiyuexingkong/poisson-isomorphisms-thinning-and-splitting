module

public import Crossing
public import DeficitBound

@[expose] public section

/-! # A quantitative exponentially small bound for D minus V -/
open Real Set
noncomputable section
namespace FinitePoissonSplitting

variable {a b : ℝ} {i : ℕ}

theorem mass_window_above (ha : 0 < a) (_hb : 0 < b) (hu : b ≤ 13/10)
    (x : ℝ) (hx : x ∈ Ioo a (a+b)) (hi : (i:ℝ) ≤ 11/10*a) :
    mass x i ≤ 6/5 * mass a i := by
  have t := sub_pos.mpr hx.1
  have p : (i:ℝ) * log (1+(x-a)/a) - (x-a) ≤ 1/6 := by
    have q := log_le_sub_one_of_pos (show 0 < 1+(x-a)/a by positivity)
    rw [add_sub_cancel_left] at q
    have w := mul_le_mul hi q (log_nonneg (by linarith [div_pos t ha])) (by positivity)
    rw [mul_assoc, mul_div_cancel₀ _ ha.ne'] at w
    linarith [hx.2]
  have r := (exp_le_exp.mpr p).trans
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  have m := mass_ratio ha t.le i
  rw [show a+(x-a) = x by ring] at m
  rw [m]
  exact mul_le_mul_of_nonneg_right (by norm_num at r; exact r) (mass_nonneg ha.le _)

theorem delta_central_negative (ha : 0 < a) (hb : 0 < b) (hu : b ≤ 13/10)
    (lo : cutoff a b < i) (hi : (i:ℝ)+1 ≤ 11/10*a) : delta a b i < 0 := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (fun x => poissonTail x (i+2))
    (fun x => mass x (i+1)) (show a < a+b by linarith)
    (fun y _ => (poissonTail_deriv y (i+1)).continuousAt.continuousWithinAt)
    (fun y _ => poissonTail_deriv y (i+1))
  rw [add_sub_cancel_left, eq_div_iff hb.ne'] at e
  have h := mass_window_above (i := i+1) ha hb hu x hx (by push_cast; exact hi)
  have w := mul_le_mul h hu hb.le
    (mul_nonneg (by norm_num) (mass_nonneg ha.le (i+1)))
  have p := above_mode ha (cutoff_ge ha hb lo)
  unfold delta
  linarith [poissonTail_succ a i,poissonTail_succ a (i+1),mass_pos ha (i+1)]

theorem poissonTilt (a t : ℝ) :
    HasSum (fun i : ℕ => exp (i*t) * mass a i) (exp (a*(exp t-1))) := by
  have h := (expTerm_hasSum (exp t*a)).mul_left (exp (-a))
  rw [← exp_add, show -a+exp t*a = a*(exp t-1) by ring] at h
  refine h.congr_fun fun i => ?_
  rw [mass, expTerm, mul_pow, exp_natCast_mul]
  ring

theorem poisson_chernoff (ha : 0 < a) (t : ℝ) (ht : 0 ≤ t) (i : ℕ) :
    poissonTail a i ≤ exp (a*(exp t - 1) - i*t) := by
  rw [exp_sub, le_div_iff₀ (exp_pos _), poissonTail, ← tsum_mul_right]
  have h := poissonTilt a t
  have b := (summable_nat_add_iff i).mpr h.summable
  have s := h.summable.sum_add_tsum_nat_add i
  rw [h.tsum_eq] at s
  refine le_trans (((mass_tail_summable a i).mul_right (exp (i*t))).tsum_le_tsum ?_ b) ?_
  · intro n
    rw [mul_comm (mass _ _)]
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) ht)) (mass_nonneg ha.le _)
  · exact le_of_le_of_eq (le_add_of_nonneg_left (Finset.sum_nonneg fun n _ =>
      mul_nonneg (exp_pos _).le (mass_nonneg ha.le _))) s

theorem poisson_upper_tail (ha : 100 ≤ a) (hb : 0 < b) (hu : b ≤ 13/10)
    (hi : 11/10*a < (i:ℝ)) : poissonTail (a+b) i ≤ exp (-(a/2000)) := by
  have p : 0 < a := by linarith
  have l : 0 < log (101/100) := log_pos (by norm_num)
  refine (poisson_chernoff (add_pos p hb) _ l.le i).trans (exp_le_exp.mpr ?_)
  have q := one_sub_inv_le_log_of_pos (show 0 < (101:ℝ)/100 by norm_num)
  have v := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) i)
  rw [exp_log (by norm_num)]
  norm_num at v
  linarith

theorem V_gap_explicit (ha : 100 ≤ a) (hb : 0 < b) (hu : b ≤ 13/10) :
    0 < D a b - V a b ∧ D a b - V a b ≤ (a+b) * exp (-(a/2000)) := by
  have p : 0 < a := by linarith
  obtain ⟨h,c,_⟩ := exists_crossing p hb
  let k := cutoff a b
  let j := k + (h-(k+1))
  have ht : 0 < delta a b (j+1) := c.after _ (by unfold j; omega)
  have l : cutoff a b < j+1 := by unfold j k; omega
  have n : 11/10 * a < ((j+2 : ℕ):ℝ) := by
    by_contra! bad
    exact ht.not_ge (delta_central_negative p hb hu l (by push_cast at bad ⊢; linarith)).le
  have e : D a b - V a b = excess (a+b) (j+2) - excess a j := c.gap_eq p hb
  have m : 0 ≤ excess a j := by
    rw [← (excess_hasSum a j).tsum_eq]
    exact tsum_nonneg fun _ => mul_nonneg (by positivity) (mass_nonneg p.le _)
  refine ⟨sub_pos.mpr (V_lt_D p hb),?_⟩
  rw [e]
  refine (sub_le_self _ m).trans ?_
  unfold excess
  exact (sub_le_self _ (mul_nonneg (by positivity)
    (poissonTail_nonneg (add_pos p hb).le _))).trans
      (mul_le_mul_of_nonneg_left (poisson_upper_tail ha hb hu n) (add_pos p hb).le)

theorem V_gap (ha : 100000000 ≤ a) (hb : 0 < b) (hu : b ≤ 13/10) :
    0 < D a b - V a b ∧ D a b - V a b ≤ exp (-(a/4000)) := by
  have h := V_gap_explicit (a := a) (by linarith) hb hu
  have q : a+b ≤ exp (a/4000) := by
    rw [show a/4000 = a/8000+a/8000 by ring, exp_add]
    have p := pow_le_pow_left₀ (show 0 ≤ a/8000+1 by linarith)
      (add_one_le_exp _) 2
    nlinarith [mul_nonneg (show 0 ≤ a by linarith) (sub_nonneg.mpr ha)]
  refine ⟨h.1, h.2.trans ((mul_le_mul_of_nonneg_right q (exp_pos _).le).trans ?_)⟩
  rw [← exp_add, show a/4000 + -(a/2000) = -(a/4000) by ring]

end FinitePoissonSplitting
