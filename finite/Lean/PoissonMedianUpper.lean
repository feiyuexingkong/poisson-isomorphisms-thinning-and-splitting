module

public import ThresholdBase
public import PoissonMedian
public import ExpTail
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # The complementary Poisson median inequality and a quantitative margin -/
open Real Set
noncomputable section
namespace FinitePoissonSplitting

variable {x a b : ℝ} {k : ℕ}

/-- Compare values using explicit derivatives. Only interior slopes matter. -/
theorem compare_values {f g : ℝ → ℝ} (hl : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (hp : ∀ x ∈ Ioo a b, 0 ≤ g x) : f a ≤ f b := by
  rcases hl.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f g h
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => hd y (Ioo_subset_Icc_self hy))
  have p := hp x hx
  rw [e, le_div_iff₀ (sub_pos.mpr h), zero_mul] at p
  exact sub_nonneg.mp p

theorem log_tangent_upper (hx : 1 ≤ x) : 2 * log x ≤ x - x⁻¹ := by
  have h := compare_values (f := fun y => y - y⁻¹ - 2 * log y)
    (g := fun y => 1 - -(y^2)⁻¹ - 2 * (1/y)) hx
    (fun y hy => ((hasDerivAt_id' y).sub (hasDerivAt_inv
      (zero_lt_one.trans_le hy.1).ne')).sub
      (((hasDerivAt_id' y).log (zero_lt_one.trans_le hy.1).ne').const_mul 2))
    (by
      intro y hy
      have p := zero_lt_one.trans hy.1
      field_simp
      nlinarith [sq_nonneg (y-1)])
  simp only [inv_one, sub_self, log_one, mul_zero] at h
  linarith

theorem log_tangent_lower (hx : 1 ≤ x) : 2 * ((x-1)/(x+1)) ≤ log x := by
  have h := compare_values (f := fun y => log y - 2 * ((y-1)/(y+1)))
    (g := fun y => 1/y - 2 * (((1-0)*(y+1) - (y-1)*(1+0))/(y+1)^2)) hx
    (by
      intro y hy
      have p := zero_lt_one.trans_le hy.1
      exact ((hasDerivAt_id' y).log p.ne').sub
        ((((hasDerivAt_id' y).sub (hasDerivAt_const y (1:ℝ))).div
          ((hasDerivAt_id' y).add (hasDerivAt_const y (1:ℝ)))
          (show y + 1 ≠ 0 by positivity)).const_mul 2))
    (by
      intro y hy
      have p := zero_lt_one.trans hy.1
      field_simp
      nlinarith [sq_nonneg (y-1)])
  simp only [log_one, sub_self, zero_div, mul_zero] at h
  linarith

theorem mass_mirror (hk : 0 < (k:ℝ)) (hx : x ∈ Ioo (0:ℝ) k) :
    mass (k-x) k ≤ mass (k+x) k := by
  have p := sub_pos.mpr hx.2
  have q := hx.1
  let r := ((k:ℝ)+x)/(k-x)
  have hr : 1 ≤ r := (one_le_div p).mpr (by linarith)
  have e : (r-1)/(r+1) = x/k := by unfold r; field_simp; ring
  have h := log_tangent_lower hr
  rw [e] at h
  have lo : 2*x ≤ k * log r := by
    have v := mul_le_mul_of_nonneg_left h hk.le
    rw [mul_left_comm, mul_div_cancel₀ _ hk.ne'] at v
    exact v
  have d := exp_le_exp.mpr lo
  rw [exp_natCast_mul, exp_log (zero_lt_one.trans_le hr)] at d
  have j := mul_le_mul_of_nonneg_left d
    (show 0 ≤ exp (-(k+x)) * (k-x)^k by positivity)
  rw [mul_right_comm, ← exp_add, show -((k:ℝ)+x)+2*x = -(k-x) by ring,
    mul_assoc (exp (-(k+x))), ← mul_pow,
    show ((k:ℝ)-x)*r = k+x by unfold r; field_simp] at j
  exact div_le_div_of_nonneg_right j (by positivity)

theorem poissonTail_upper_half (hk : 0 < (k:ℝ)) : poissonTail k (k+1) ≤ 1/2 := by
  have h := compare_values
    (f := fun x => poissonTail (k+x) (k+1) + poissonTail (k-x) (k+1))
    (g := fun x => mass (k+x) k * (0+1) + mass (k-x) k * (0-1)) hk.le
    (fun x _ => ((poissonTail_deriv (k+x) k).comp x
      ((hasDerivAt_const x (k:ℝ)).add (hasDerivAt_id' x))).add
      ((poissonTail_deriv (k-x) k).comp x
        ((hasDerivAt_const x (k:ℝ)).sub (hasDerivAt_id' x))))
    (fun x hx => by linarith [mass_mirror hk hx])
  have e : poissonTail 0 (k+1) = 0 := by
    unfold poissonTail
    have w (i : ℕ) : mass 0 (i+(k+1)) = 0 := by
      rw [mass, zero_pow (show i+(k+1) ≠ 0 by omega), mul_zero, zero_div]
    simp only [w, tsum_zero]
  rw [add_zero, sub_zero, sub_self, e] at h
  linarith [poissonTail_le_one (show 0 ≤ (k:ℝ)+k by positivity) (k+1)]

theorem mass_rate_mono (ha : 0 < a) (h : a ≤ b) (hk : b ≤ (k:ℝ)) :
    mass a k ≤ mass b k := by
  cases k with
  | zero => norm_num at hk; linarith
  | succ k =>
    refine compare_values (f := fun x => mass x (k+1))
      (g := fun x => mass x k - mass x (k+1)) h (fun x _ => mass_deriv x k) ?_
    intro x hx
    have z := mul_le_mul_of_nonneg_right (hx.2.le.trans hk) (mass_nonneg (ha.trans hx.1).le k)
    rw [Nat.cast_add_one, ← mass_succ] at z
    exact sub_nonneg.mpr (le_of_mul_le_mul_left z (by positivity))

theorem poissonTail_margin (ha : 0 < a) (h : a < (k:ℝ)) :
    poissonTail a (k+1) + (k-a) * mass a k ≤ 1/2 := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (fun x => poissonTail x (k+1))
    (fun x => mass x k) h
    (fun y _ => (poissonTail_deriv y k).continuousAt.continuousWithinAt)
    (fun y _ => poissonTail_deriv y k)
  have le := mass_rate_mono ha hx.1.le hx.2.le
  rw [e, le_div_iff₀ (sub_pos.mpr h)] at le
  linarith [poissonTail_upper_half (ha.trans h)]

theorem cutoff_margin (ha : 100 ≤ a) (hb : 1289/1000 ≤ b) :
    a + 3/5 < (cutoff a b : ℝ) + 1 := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have pr : 1 < 1+b/a := by linarith [div_pos pb pa]
  have h := log_tangent_upper pr.le
  have m : a + 3/5 ≤ b / log (1+b/a) := by
    apply (le_div_iff₀ (log_pos pr)).mpr
    have t := mul_le_mul_of_nonneg_left h (show 0 ≤ a+3/5 by positivity)
    suffices q : (a+3/5) * ((1+b/a) - (1+b/a)⁻¹) ≤ 2*b by linarith
    have r : 0 < a+b := by positivity
    rw [show 1+b/a-(1+b/a)⁻¹ = ((2*a+b)/(a*(a+b)))*b by field_simp; ring, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ pb.le
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  exact m.trans_lt (Nat.lt_floor_add_one _)

theorem poissonTail_window_bound (ha : 0 < a) (hk : a ≤ (k:ℝ)) :
    poissonTail a k ≤ (2 * √a + 1) * mass a k := by
  have e : poissonTail a k = exp (-a) * expTail a k := by
    simp only [poissonTail, expTail, mass_eq, tsum_mul_left]
  rw [e, mass_eq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (expTail_bound ha hk) (exp_pos _).le

end FinitePoissonSplitting
