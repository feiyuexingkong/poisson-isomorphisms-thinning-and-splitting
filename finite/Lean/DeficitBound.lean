module

public import PoissonMedianUpper

@[expose] public section

/-!
# Lower bounds on the tail difference from a logarithmic secant

Above the endpoint cutoff each atom dominates its value at the smaller
rate. The linear term in the exponential gives a further quantitative gain.
-/
open Real Set
noncomputable section
namespace FinitePoissonSplitting

variable {a b x : ℝ} {i : ℕ}

def secant (a b : ℝ) := log (1+b/a) / b

theorem secant_pos (ha : 0 < a) (hb : 0 < b) : 0 < secant a b :=
  div_pos (log_pos (by linarith [div_pos hb ha])) hb

theorem secant_le (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo 0 b) :
    x * secant a b ≤ log (1+x/a) := by
  have p : 1 < 1+x/a := by linarith [div_pos hx.1 ha]
  have q : 1+x/a < 1+b/a := by linarith [div_lt_div_of_pos_right hx.2 ha]
  have g := strictConcaveOn_log_Ioi.secant_strict_mono
    (a := 1) (x := 1+x/a) (y := 1+b/a) zero_lt_one
      (zero_lt_one.trans p) (zero_lt_one.trans (p.trans q)) p.ne' (p.trans q).ne' q
  rw [log_one, sub_zero, sub_zero, add_sub_cancel_left, add_sub_cancel_left,
    div_lt_div_iff₀ (div_pos hb ha) (div_pos hx.1 ha)] at g
  rw [secant, ← mul_div_assoc, div_le_iff₀ hb]
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right ha] at g
  linarith

theorem mass_ratio (ha : 0 < a) (hx : 0 ≤ x) (i : ℕ) :
    mass (a+x) i = exp ((i:ℝ) * log (1+x/a) - x) * mass a i := by
  have e : 0 < 1+x/a := by positivity
  have r : (1+x/a)*a = a+x := by field_simp
  rw [mass, mass, sub_eq_add_neg, exp_add, exp_natCast_mul, exp_log e,
    neg_add, exp_add, ← r, mul_pow]
  ring

theorem mass_secant (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo 0 b) (i : ℕ) :
    (1+x*(i*secant a b-1))*mass a i ≤ mass (a+x) i := by
  rw [mass_ratio ha hx.1.le]
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg ha.le _)
  have h := mul_le_mul_of_nonneg_left (secant_le ha hb hx) (Nat.cast_nonneg (α := ℝ) i)
  linarith [add_one_le_exp (i*log (1+x/a)-x)]

theorem tail_secant (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    (b + b^2/2*(i*secant a b-1)) * mass a i ≤
      poissonTail (a+b) (i+1) - poissonTail a (i+1) := by
  let s := i*secant a b-1
  let f (x : ℝ) := poissonTail (a+x) (i+1) - (x + x^2/2*s) * mass a i
  let g (x : ℝ) := mass (a+x) i - (1+x*s)*mass a i
  have h : f 0 ≤ f b := by
    apply compare_values (g := g) hb.le
    · intro x _
      have d := (poissonTail_deriv (a+x) i).comp x
        ((hasDerivAt_const x a).add (hasDerivAt_id' x))
      have p := ((hasDerivAt_id' x).add
        ((((hasDerivAt_id' x).pow 2).div_const 2).mul_const s)).mul_const (mass a i)
      change HasDerivAt (fun t => poissonTail (a+t) (i+1) - (t + t^2/2*s)*mass a i)
        (mass (a+x) i - (1+x*s)*mass a i) x
      convert d.sub p using 1
      · rfl
      · norm_num
    · intro x hx
      exact sub_nonneg.mpr (mass_secant ha hb hx i)
  simp only [f, s, add_zero, zero_pow (show 2 ≠ 0 by norm_num), zero_div,
    zero_mul, sub_zero] at h
  linarith

theorem cutoff_ge (ha : 0 < a) (hb : 0 < b) (hi : cutoff a b < i) :
    a < (i : ℝ) := by
  have g : (cutoff a b : ℝ)+1 ≤ i := by exact_mod_cast hi
  exact (cutoff_bounds ha hb).1.trans_le g

theorem secant_slope_positive (ha : 0 < a) (hb : 0 < b) (hi : cutoff a b < i) :
    0 < i * secant a b - 1 := by
  have l : 0 < log (1+b/a) := log_pos (by linarith [div_pos hb ha])
  have k := (div_lt_iff₀ l).mp ((Nat.floor_lt (div_pos hb l).le).mp hi)
  rw [secant, ← mul_div_assoc, sub_pos, one_lt_div hb]
  exact k

theorem delta_floor (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    (b-1+b^2/2*(((i:ℝ)+1)*secant a b-1)) * mass a (i+1) - mass a i ≤
      delta a b i := by
  have g := tail_secant ha hb (i+1)
  rw [Nat.cast_add_one] at g
  unfold delta
  linarith [poissonTail_succ a i, poissonTail_succ a (i+1)]

theorem delta_basic (ha : 0 < a) (hb : 0 < b) (hi : cutoff a b < i) :
    (b-1) * mass a (i+1) - mass a i ≤ delta a b i := by
  have p := secant_slope_positive ha hb (show cutoff a b < i+1 by omega)
  rw [Nat.cast_add_one] at p
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (by positivity) p.le)) (mass_nonneg ha.le _)) le_rfl)
    (delta_floor ha hb i)

theorem above_mode (ha : 0 < a) (hi : a < (i:ℝ)) : mass a (i+1) ≤ mass a i := by
  apply le_of_mul_le_mul_left _ (show 0 < (i:ℝ)+1 by positivity)
  rw [mass_succ]
  exact mul_le_mul_of_nonneg_right (by linarith) (mass_nonneg ha.le _)

theorem secant_lower (ha : 0 < a) (hb : 0 < b) : 1/(a+b) ≤ secant a b := by
  have g := one_sub_inv_le_log_of_pos (show 0 < 1+b/a by positivity)
  rw [secant, le_div_iff₀ hb, show (1:ℝ)/(a+b)*b = 1-(1+b/a)⁻¹ by field_simp; ring]
  exact g

/-- A uniform regime in which every deficit vanishes. -/
theorem V_large_small_side (ha : 3 ≤ a) (hb : 3 ≤ b) : V a b = b * exp (-b) := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have c : 1/a ≤ b^2/2*(1/(a+b)) := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ b^2-2 by nlinarith) (sub_nonneg.mpr ha)]
  have w : b ≤ a*(b-2) := by nlinarith
  have e (j : ℕ) : deficit a b j = 0 := by
    let i := cutoff a b + 1 + j
    have hi : cutoff a b < i := by unfold i; omega
    have z : ((i:ℝ)+1-a-b)/a ≤ b^2/2*(((i:ℝ)+1)*secant a b-1) := by
      by_cases q : (i:ℝ)+1 ≤ a+b
      · have p := secant_slope_positive pa pb (show cutoff a b < i+1 by omega)
        rw [Nat.cast_add_one] at p
        exact (div_nonpos_of_nonpos_of_nonneg (by linarith) pa.le).trans
          (mul_nonneg (by positivity) p.le)
      calc
        _ = 1/a * (i+1-a-b) := by ring
        _ ≤ b^2/2*(1/(a+b))*(i+1-a-b) :=
          mul_le_mul_of_nonneg_right c (by linarith)
        _ = b^2/2*((i+1)*(1/(a+b))-1) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub
          (mul_le_mul_of_nonneg_left (secant_lower pa pb) (by positivity)) le_rfl)
          (by positivity)
    have q : ((i:ℝ)+1)/a ≤ b-1+b^2/2*(((i:ℝ)+1)*secant a b-1) := by
      rw [div_le_iff₀ pa] at z ⊢
      linarith
    have d : ((i:ℝ)+1)/a * mass a (i+1) = mass a i := by
      rw [div_mul_eq_mul_div, mass_succ, mul_div_cancel_left₀ _ pa.ne']
    apply max_eq_right
    apply neg_nonpos.mpr
    refine le_trans ?_ (delta_floor pa pb i)
    exact sub_nonneg.mpr (d.ge.trans (mul_le_mul_of_nonneg_right q (mass_nonneg pa.le _)))
  simp only [V,e,tsum_zero,sub_zero]

theorem secant_gain (ha : 100 ≤ a) (hb : 1289/1000 ≤ b) (hu : b ≤ 2)
    (hi : cutoff a b < i) :
    3/(4*a) * (i+1-a-b) ≤ b^2/2*(((i:ℝ)+1)*secant a b-1) := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  by_cases q : (i:ℝ)+1 ≤ a+b
  · have p := secant_slope_positive pa pb (show cutoff a b < i+1 by omega)
    rw [Nat.cast_add_one] at p
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans
      (mul_nonneg (by positivity) p.le)
  have z : 3/(4*a) ≤ b^2/2*(1/(a+b)) := by
    field_simp
    have l : 8/5 < b^2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left l pa]
  calc
    _ ≤ b^2/2*(1/(a+b))*(i+1-a-b) :=
      mul_le_mul_of_nonneg_right z (by linarith)
    _ = b^2/2*((i+1)*(1/(a+b))-1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub
      (mul_le_mul_of_nonneg_left (secant_lower pa pb) (by positivity)) le_rfl)
      (by positivity)

/-- A bound that telescopes over the whole tail. -/
theorem deficit_refined (ha : 100 ≤ a) (hb : 1289/1000 ≤ b) (hu : b ≤ 2)
    (hi : cutoff a b < i) :
    max (-delta a b i) 0 ≤ 1/4 * (mass a i - mass a (i+1)) +
      (2-b+3*b/(4*a)) * mass a (i+1) := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have g := mul_le_mul_of_nonneg_right (secant_gain ha hb hu hi) (mass_nonneg pa.le (i+1))
  refine max_le ?_ ?_
  · have e : 3/(4*a) * (i+1-a-b) * mass a (i+1) =
        3/4 * (mass a i - mass a (i+1)) - 3*b/(4*a) * mass a (i+1) := by
      field_simp
      linarith [mass_succ a i]
    rw [e] at g
    linarith [delta_floor pa pb i]
  · exact add_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (above_mode pa (cutoff_ge pa pb hi))))
      (mul_nonneg (add_nonneg (sub_nonneg.mpr hu) (by positivity)) (mass_nonneg pa.le _))

theorem deficit_sum_bound (ha : 0 < a) (hb : 0 < b) {c d : ℝ}
    (bound : ∀ i, cutoff a b < i → max (-delta a b i) 0 ≤
      c * (mass a i - mass a (i+1)) + d * mass a (i+1)) :
    (∑' j, deficit a b j) ≤ c * mass a (cutoff a b + 1) +
      d * poissonTail a (cutoff a b + 2) := by
  let k := cutoff a b + 1
  have p := (mass_tail_summable a k).hasSum
  have q := (mass_tail_summable a (k+1)).hasSum
  have h := ((p.sub q).mul_left c).add (q.mul_left d)
  change HasSum _ (c*(poissonTail a k - poissonTail a (k+1)) +
    d * poissonTail a (k+1)) at h
  rw [poissonTail_succ a k, add_sub_cancel_right] at h
  change _ ≤ c * mass a k + d * poissonTail a (k+1)
  rw [← h.tsum_eq]
  refine (deficit_summable ha hb).tsum_le_tsum (fun j => ?_) h.summable
  simpa only [deficit, k, Nat.add_comm (cutoff a b + 1) j, Nat.add_assoc] using
    (bound (cutoff a b + 1 + j) (by omega))

end FinitePoissonSplitting
