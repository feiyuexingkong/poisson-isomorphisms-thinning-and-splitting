module

public import PoissonMedianUpper

@[expose] public section

/-!
# A quantitative central Poisson expansion without a normal approximation

Write pₖ for the mass at k when the mean is k and Fₖ for the mass
from k upwards minus one half. On the unit interval [k,k+1] compare
the drops of pₖ and Fₖ. Summation gives the coefficient 1/3 and a
pointwise error ≤ pₖ/k.
-/
open Real Set Filter
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting

def centerMass (k : ℕ) := mass k k
def centerHalf (k : ℕ) := poissonTail k k - 1/2

variable {k : ℕ} {x y : ℝ}

theorem centerMass_pos (hk : 0 < (k:ℝ)) : 0 < centerMass k := mass_pos hk k

theorem centerMass_succ (k : ℕ) : centerMass (k+1) = mass (k+1 : ℝ) k := by
  rw [centerMass, Nat.cast_add_one]
  exact mul_left_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0) (mass_succ _ _)

theorem centerMass_zero_limit : Tendsto centerMass atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨d,hd⟩ := exists_nat_gt (exp 1 / ε)
  have p : 0 < (d:ℝ) := (by positivity : 0 < exp 1 / ε).trans hd
  refine ⟨d^2, fun n hn => ?_⟩
  have h : (d:ℝ)^2 ≤ n := by exact_mod_cast hn
  have u := (sq_pos_of_pos p).trans_le h
  rw [Real.dist_eq, sub_zero, abs_of_pos (centerMass_pos u)]
  exact (mass_uniform_bound u p h).trans_lt
    ((div_lt_iff₀ p).mpr (by linarith [(div_lt_iff₀ hε).mp hd]))

theorem centerHalf_zero_limit : Tendsto centerHalf atTop (𝓝 0) := by
  have u : ∀ᶠ k : ℕ in atTop, 0 < (k:ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact_mod_cast hk
  refine squeeze_zero' ?_ ?_ centerMass_zero_limit
  · filter_upwards [u] with k hk
    exact sub_nonneg.mpr (poissonTail_half hk le_rfl)
  · filter_upwards [u] with k hk
    rw [centerHalf, centerMass, poissonTail_succ]
    linarith [poissonTail_upper_half hk]

theorem mass_rate_deriv (hx : 0 < x) (k : ℕ) :
    HasDerivAt (fun t => mass t k) (((k:ℝ)-x) / x * mass x k) x := by
  cases k with
  | zero =>
    simp only [mass_eq, expTerm_zero, mul_one, Nat.cast_zero]
    convert (hasDerivAt_id' x).neg.exp using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  | succ i =>
    convert mass_deriv x i using 1
    rw [Nat.cast_add_one]
    field_simp
    linarith [mass_succ x i]

theorem mass_decreases (hk : (k:ℝ) ≤ x) (hx : 0 < x) (hy : x ≤ y) :
    mass y k ≤ mass x k := by
  have w := compare_values (f := fun z => -mass z k)
    (g := fun z => -(((k:ℝ)-z)/z * mass z k)) hy
    (fun z hz => (mass_rate_deriv (hx.trans_le hz.1) k).neg)
    (fun z hz => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by linarith [hz.1]) (hx.le.trans hz.1.le))
        (mass_nonneg (hx.le.trans hz.1.le) k)))
  exact neg_le_neg_iff.mp w

theorem compare_derivs {f f' g g' : ℝ → ℝ} (h : x ≤ y)
    (df : ∀ t ∈ Icc x y, HasDerivAt f (f' t) t)
    (dg : ∀ t ∈ Icc x y, HasDerivAt g (g' t) t)
    (le : ∀ t ∈ Ioo x y, f' t ≤ g' t) :
    f y - f x ≤ g y - g x := by
  have w := compare_values (f := g-f) (g := g'-f') h
    (fun t ht => (dg t ht).sub (df t ht)) (fun t ht => sub_nonneg.mpr (le t ht))
  simp only [Pi.sub_apply] at w
  linarith

def lowerSlope (k : ℕ) := centerMass (k+1) / (k+1 : ℝ)
def upperSlope (k : ℕ) := centerMass k / (k:ℝ)

theorem centered_loss (hk : 0 < (k:ℝ)) (hx : x ∈ Icc (0:ℝ) 1) :
    x^2/2 * lowerSlope k ≤ centerMass k - mass (k+x) k ∧
    centerMass k - mass (k+x) k ≤ x^2/2 * upperSlope k := by
  let f (t : ℝ) := -mass (k+t) k
  let g (t : ℝ) := t * (mass (k+t) k / (k+t))
  have df (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt f (g t) t := by
    have p := add_pos_of_pos_of_nonneg hk ht.1
    have d := (mass_rate_deriv p k).comp t
      ((hasDerivAt_const t (k:ℝ)).add (hasDerivAt_id' t))
    convert d.neg using 1
    · rfl
    · unfold g
      ring
  have dp (c t : ℝ) (_ : t ∈ Icc 0 x) :
      HasDerivAt (fun z => z^2/2*c) (t*c) t := by
    convert (((hasDerivAt_id' t).pow 2).div_const 2).mul_const c using 1
    norm_num
  have lt (t : ℝ) (ht : t ∈ Ioo 0 x) : t*lowerSlope k ≤ g t := by
    have p := add_pos hk ht.1
    have q : (k:ℝ)+t ≤ k+1 := by linarith [ht.2,hx.2]
    rw [lowerSlope, centerMass_succ]
    apply mul_le_mul_of_nonneg_left _ ht.1.le
    exact (div_le_div_of_nonneg_right (mass_decreases (k := k)
      (by linarith [ht.1]) p q) (p.le.trans q)).trans
        (div_le_div_of_nonneg_left (mass_nonneg p.le _) p q)
  have gt (t : ℝ) (ht : t ∈ Ioo 0 x) : g t ≤ t*upperSlope k := by
    apply mul_le_mul_of_nonneg_left _ ht.1.le
    exact (div_le_div_of_nonneg_right (mass_rate_max (add_pos hk ht.1) hk)
      (add_pos hk ht.1).le).trans (div_le_div_of_nonneg_left (mass_nonneg hk.le _) hk
        (le_add_of_nonneg_right ht.1.le))
  have l := compare_derivs hx.1 (dp (lowerSlope k)) df lt
  have u := compare_derivs hx.1 df (dp (upperSlope k)) gt
  simp only [f, add_zero, zero_pow (show 2 ≠ 0 by norm_num), zero_div, zero_mul, sub_zero] at l u
  unfold centerMass
  constructor <;> linarith

theorem centerMass_difference (hk : 0 < (k:ℝ)) :
    lowerSlope k / 2 ≤ centerMass k - centerMass (k+1) ∧
    centerMass k - centerMass (k+1) ≤ upperSlope k / 2 := by
  have h := centered_loss hk (right_mem_Icc.mpr zero_le_one)
  rw [← centerMass_succ k] at h
  constructor <;> linarith [h.1,h.2]

theorem centerHalf_difference (hk : 0 < (k:ℝ)) :
    lowerSlope k / 6 ≤ centerHalf k - centerHalf (k+1) ∧
    centerHalf k - centerHalf (k+1) ≤ upperSlope k / 6 := by
  let f (t : ℝ) := t * centerMass k - poissonTail (k+t) (k+1)
  let g (t : ℝ) := centerMass k - mass (k+t) k
  have df (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (g t) t := by
    have d := (poissonTail_deriv (k+t) k).comp t
      ((hasDerivAt_const t (k:ℝ)).add (hasDerivAt_id' t))
    convert ((hasDerivAt_id' t).mul_const (centerMass k)).sub d using 1
    · rfl
    · simp [g]
  have dp (c t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun z => z^3/6*c) (t^2/2*c) t := by
    convert (((hasDerivAt_id' t).pow 3).div_const 6).mul_const c using 1
    simp only [Nat.cast_ofNat, show 3-1 = (2:ℕ) by norm_num]
    ring
  have l := compare_derivs zero_le_one (dp (lowerSlope k)) df
    (fun _ ht => (centered_loss hk (Ioo_subset_Icc_self ht)).1)
  have u := compare_derivs zero_le_one df (dp (upperSlope k))
    (fun _ ht => (centered_loss hk (Ioo_subset_Icc_self ht)).2)
  have e : centerHalf k - centerHalf (k+1) = f 1 - f 0 := by
    simp only [centerHalf, f, centerMass, Nat.cast_add_one, zero_mul, one_mul, add_zero]
    linarith [poissonTail_succ (k:ℝ) k]
  rw [e]
  constructor <;> linarith

theorem slope_comparison (hk : 0 < (k:ℝ)) :
    upperSlope k - lowerSlope k ≤ 3/k * lowerSlope k := by
  have one : 1 ≤ (k:ℝ) := by
    have p : 0 < k := by exact_mod_cast hk
    exact_mod_cast p
  have h := (centerMass_difference hk).2
  unfold upperSlope at h
  field_simp at h
  unfold upperSlope lowerSlope
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < 2*(k:ℝ) by positivity)
  have l := mul_le_mul_of_nonneg_right h (show 0 ≤ (k:ℝ)+3 by positivity)
  have p := mul_nonneg (sub_nonneg.mpr one) (centerMass_pos hk).le
  linarith

def centerError (k : ℕ) := centerHalf k - centerMass k / 3

theorem centerError_step (hk : 0 < (k:ℝ)) :
    |centerError k - centerError (k+1)| ≤ (centerMass k - centerMass (k+1))/k := by
  obtain ⟨m,n⟩ := centerMass_difference hk
  obtain ⟨p,q⟩ := centerHalf_difference hk
  have s := slope_comparison hk
  have v : (upperSlope k - lowerSlope k)/6 ≤ (centerMass k - centerMass (k+1))/k := by
    calc
      _ ≤ (3/k * lowerSlope k)/6 := div_le_div_of_nonneg_right s (by norm_num)
      _ = (lowerSlope k/2)/k := by ring
      _ ≤ _ := div_le_div_of_nonneg_right m hk.le
  unfold centerError
  rw [abs_le]
  constructor <;> linarith

theorem centerError_limit : Tendsto centerError atTop (𝓝 0) := by
  have h := centerHalf_zero_limit.sub (centerMass_zero_limit.div_const 3)
  unfold centerError
  simpa only [zero_div, sub_zero] using h

theorem centerError_bound (hk : 0 < (k:ℝ)) :
    |poissonTail k k - 1/2 - centerMass k / 3| ≤ centerMass k / k := by
  have step (i : ℕ) (hi : k ≤ i) :
      |centerError i - centerError (i+1)| ≤ (centerMass i - centerMass (i+1))/k := by
    have q : (k:ℝ) ≤ i := by exact_mod_cast hi
    have p := hk.trans_le q
    have a := centerError_step p
    have w : centerMass (i+1) ≤ centerMass i := by
      rw [centerMass_succ]
      exact mass_rate_max (by positivity) p
    exact a.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr w) hk q)
  have all (n : ℕ) (hn : k ≤ n) :
      |centerError k - centerError n| ≤ (centerMass k - centerMass n)/k := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      refine (abs_sub_le _ (centerError n) _).trans ((add_le_add ih (step n h)).trans ?_)
      exact le_of_eq (by ring)
  have l := (tendsto_const_nhds (x := centerError k) |>.sub centerError_limit).abs
  have r := (tendsto_const_nhds (x := centerMass k) |>.sub centerMass_zero_limit).div_const
    (k:ℝ)
  have h := le_of_tendsto_of_tendsto l r (eventually_atTop.mpr ⟨k,all⟩)
  rw [sub_zero, sub_zero] at h
  exact h

end FinitePoissonSplitting
