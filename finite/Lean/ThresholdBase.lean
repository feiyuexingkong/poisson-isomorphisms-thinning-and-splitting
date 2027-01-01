module

public import FiniteCriterion
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! # The threshold equation and exact derivatives of the finite criterion -/
open Real Set
noncomputable section
namespace FinitePoissonSplitting

def thresholdFn (b : ℝ) := b/2 + b * exp (-b) - 1

theorem thresholdFn_deriv (x : ℝ) :
    HasDerivAt thresholdFn (1/2 + (1-x)*exp (-x)) x := by
  have h := (((hasDerivAt_id' x).div_const 2).add
    ((hasDerivAt_id' x).mul (hasDerivAt_id' x).neg.exp)).sub (hasDerivAt_const x (1 : ℝ))
  convert h using 1
  · rfl
  simp only [Pi.neg_apply]
  ring

theorem thresholdFn_deriv_lb (x : ℝ) :
    1/2 - exp (-2) ≤ deriv thresholdFn x := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (x-2)) (exp_pos (-x)).le
  rw [← exp_add, show x-2 + -x = -2 by ring] at h
  rw [(thresholdFn_deriv x).deriv]
  linarith

theorem thresholdFn_strictMono : StrictMono thresholdFn := by
  apply strictMono_of_deriv_pos
  intro x
  refine lt_of_lt_of_le ?_ (thresholdFn_deriv_lb x)
  rw [sub_pos, exp_neg, inv_eq_one_div, one_div_lt_one_div (by positivity) (by norm_num)]
  linarith [add_one_le_exp 2]

structure ThresholdRoot (b : ℝ) : Prop where
  pos : 0 < b
  eqn : b + 2*b*exp (-b) = 2

variable {x y : ℝ}

theorem ThresholdRoot.zero (p : ThresholdRoot x) : thresholdFn x = 0 := by
  unfold thresholdFn
  linarith [p.eqn]

theorem ThresholdRoot.unique (p : ThresholdRoot x) (q : ThresholdRoot y) : x = y :=
  thresholdFn_strictMono.injective (p.zero.trans q.zero.symm)

theorem thresholdFn_sign (x : ℝ) :
    thresholdFn x * exp x = x - (1-x/2) * exp x := by
  rw [thresholdFn, sub_mul, add_mul, mul_assoc, ← exp_add, neg_add_cancel, exp_zero]
  ring

private theorem threshold_lo : thresholdFn (1289/1000) < 0 := by
  have l : 19049/10000 < exp (1289/2000) := by
    have h := (abs_le.mp (exp_bound (x := 1289/2000) (by norm_num)
      (show 0 < 8 by norm_num))).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have d := pow_lt_pow_left₀ l (by norm_num) (show 2 ≠ 0 by norm_num)
  rw [sq (exp _), ← exp_add, show (1289:ℝ)/2000+1289/2000 = 1289/1000 by norm_num] at d
  apply lt_of_mul_lt_mul_right _ (exp_pos (1289/1000)).le
  rw [thresholdFn_sign, zero_mul]
  linarith

private theorem threshold_hi : 0 < thresholdFn (129/100) := by
  have l : exp (129/200) < 19062/10000 := by
    have h := exp_bound' (x := 129/200) (by norm_num) (by norm_num) (show 0 < 8 by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have d := pow_lt_pow_left₀ l (exp_pos _).le (show 2 ≠ 0 by norm_num)
  rw [sq (exp _), ← exp_add, show (129:ℝ)/200+129/200 = 129/100 by norm_num] at d
  apply lt_of_mul_lt_mul_right _ (exp_pos (129/100)).le
  rw [thresholdFn_sign, zero_mul]
  linarith

theorem exists_threshold : ∃ b, ThresholdRoot b ∧ 1289/1000 < b ∧ b < 129/100 := by
  have c : Continuous thresholdFn := continuous_iff_continuousAt.mpr fun x =>
    (thresholdFn_deriv x).continuousAt
  obtain ⟨b,hb,e⟩ := intermediate_value_Icc (show (1289:ℝ)/1000 ≤ 129/100 by norm_num)
    c.continuousOn ⟨threshold_lo.le, threshold_hi.le⟩
  refine ⟨b, ⟨lt_of_lt_of_le (by norm_num) hb.1, ?_⟩, lt_of_le_of_ne hb.1 ?_,
    lt_of_le_of_ne hb.2 ?_⟩
  · unfold thresholdFn at e
    linarith
  · rintro rfl
    exact threshold_lo.ne e
  · rintro rfl
    exact threshold_hi.ne' e

theorem ThresholdRoot.bounds (p : ThresholdRoot x) : 1289/1000 < x ∧ x < 129/100 := by
  obtain ⟨b,hb,g⟩ := exists_threshold
  rwa [p.unique hb]

theorem expTerm_deriv (x : ℝ) (k : ℕ) :
    HasDerivAt (fun y => expTerm y (k+1)) (expTerm x k) x := by
  induction k with
  | zero => simpa using hasDerivAt_id' x
  | succ k h =>
    have d := ((hasDerivAt_id' x).mul h).div_const ((k:ℝ)+1+1)
    have e (y : ℝ) : expTerm y (k+1+1) = y * expTerm y (k+1) / (k+1+1 : ℝ) := by
      apply (eq_div_iff (by positivity)).mpr
      simpa only [Nat.cast_add_one, mul_comm (expTerm _ _)] using expTerm_succ y (k+1)
    simp only [e]
    convert d using 1
    apply (eq_div_iff (by positivity)).mpr
    linarith [expTerm_succ x k]

theorem mass_deriv (x : ℝ) (k : ℕ) :
    HasDerivAt (fun y => mass y (k+1)) (mass x k - mass x (k+1)) x := by
  simp only [mass_eq]
  convert (hasDerivAt_id' x).neg.exp.mul (expTerm_deriv x k) using 1
  simp only [Pi.neg_apply]
  ring

theorem poissonTail_deriv (x : ℝ) (k : ℕ) :
    HasDerivAt (fun y => poissonTail y (k+1)) (mass x k) x := by
  induction k with
  | zero =>
    have e (y : ℝ) : poissonTail y (0+1) = 1 - exp (-y) := by
      have h := poissonTail_succ y 0
      rw [poissonTail_zero, mass_eq, expTerm_zero, mul_one] at h
      exact eq_sub_of_add_eq' h.symm
    simp only [e, mass_eq, expTerm_zero, mul_one]
    convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x).neg.exp using 1
    simp
  | succ k h =>
    have e (y : ℝ) : poissonTail y (k+1+1) = poissonTail y (k+1) - mass y (k+1) :=
      eq_sub_of_add_eq' (poissonTail_succ y (k+1)).symm
    simp only [e]
    convert h.sub (mass_deriv x k) using 1
    ring

theorem excess_deriv (x : ℝ) (k : ℕ) :
    HasDerivAt (fun y => excess y k) (poissonTail x k) x := by
  cases k with
  | zero => simpa [excess] using hasDerivAt_id' x
  | succ k =>
    unfold excess
    convert ((hasDerivAt_id' x).mul (poissonTail_deriv x k)).sub
      ((poissonTail_deriv x (k+1)).const_mul ((k+1 : ℕ) : ℝ)) using 1
    simp only [Nat.cast_add_one]
    linarith [mass_succ x k]

theorem poissonTail_rate_mono (k : ℕ) (hx : 0 ≤ x) (h : x ≤ y) :
    poissonTail x k ≤ poissonTail y k := by
  cases k with
  | zero => simp
  | succ k =>
    rcases h.eq_or_lt with rfl|hlt
    · exact le_rfl
    obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope
      (fun x => poissonTail x (k+1)) (fun x => mass x k) hlt
      (fun w _ => (poissonTail_deriv w k).continuousAt.continuousWithinAt)
      (fun w _ => poissonTail_deriv w k)
    have hm := mass_nonneg (hx.trans hz.1.le) k
    rw [e] at hm
    rw [le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hm
    exact sub_nonneg.mp hm

theorem excess_bounds (k : ℕ) (hx : 0 ≤ x) (hy : 0 < y) :
    y * poissonTail x k ≤ excess (x+y) k - excess x k ∧
    excess (x+y) k - excess x k ≤ y * poissonTail (x+y) k := by
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope
    (fun x => excess x k) (fun x => poissonTail x k) (show x < x+y by linarith)
    (fun w _ => (excess_deriv w k).continuousAt.continuousWithinAt)
    (fun w _ => excess_deriv w k)
  rw [add_sub_cancel_left, eq_div_iff hy.ne', mul_comm] at e
  rw [← e]
  exact ⟨mul_le_mul_of_nonneg_left (poissonTail_rate_mono k hx hz.1.le) hy.le,
    mul_le_mul_of_nonneg_left (poissonTail_rate_mono k (hx.trans hz.1.le) hz.2.le) hy.le⟩

end FinitePoissonSplitting
