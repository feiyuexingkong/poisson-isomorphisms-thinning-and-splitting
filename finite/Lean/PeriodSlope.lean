module

public import Asymptotics

@[expose] public section

/-!
# The lower envelope on a single lattice period

The minimizing cutoff is used only at the starting point of the
interval. The comparison at the other endpoint uses the same fixed
cutoff. No regularity of the first positive index is required.
-/
open Real Set
noncomputable section
namespace FinitePoissonSplitting

variable {a b x y : ℝ} {k m h : ℕ}

def shiftedExcess (k : ℕ) (x y : ℝ) := excess (x+y) (k+2) - excess x k
def partialTest (k m : ℕ) (x y : ℝ) :=
  y * exp (-y) + shiftedExcess k x y - shiftedExcess m x y

theorem D_eq_shift (a b : ℝ) :
    D a b = b * exp (-b) + shiftedExcess (cutoff a b) a b := by
  let k := cutoff a b
  change excess (a+b) k - excess a k - poissonTail (a+b) (k+1) -
    poissonTail (a+b) (k+2) + b * exp (-b) =
    b * exp (-b) + (excess (a+b) (k+2) - excess a k)
  linarith [excess_diff (a+b) k,excess_diff (a+b) (k+1)]

theorem V_le_partial (ha : 0 < a) (hb : 0 < b) (e : cutoff a b = k) (d : k ≤ m) :
    V a b ≤ partialTest k m a b := by
  let f (i : ℕ) := max (delta a b (k+1+i)) 0
  have s : HasSum f (D a b - V a b) := by
    subst k
    exact D_sub_V ha hb
  have t : HasSum (fun i => f (i+(m-k))) (D a b - V a b -
      ∑ i ∈ Finset.range (m-k), f i) := by
    rw [hasSum_nat_add_iff, sub_add_cancel]
    exact s
  have p : 0 ≤ ∑ i ∈ Finset.range (m-k), f i := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have v : shiftedExcess m a b ≤ D a b - V a b - ∑ i ∈ Finset.range (m-k), f i := by
    apply hasSum_le _ (delta_from ha hb m) t
    intro i
    unfold f
    rw [show k+1+(i+(m-k)) = m+1+i by omega]
    exact le_max_left _ _
  rw [D_eq_shift,e] at v
  unfold partialTest
  linarith

theorem Crossing.minimizer (c : Crossing a b h) (ha : 0 < a) (hb : 0 < b) :
    ∃ m : ℕ, cutoff a b ≤ m ∧ 0 < delta a b (m+1) ∧
      V a b = partialTest (cutoff a b) m a b := by
  let k := cutoff a b
  let m := k + (h-(k+1))
  refine ⟨m,by unfold m k; omega, c.after _ (by unfold m; omega),?_⟩
  have e : D a b - V a b = shiftedExcess m a b := c.gap_eq ha hb
  rw [D_eq_shift] at e
  unfold partialTest
  linarith

theorem delta_at_center (ha : 1000000000 ≤ a) (hb : 0 < b) (hu : b ≤ 13/10)
    (l : a ≤ (k:ℝ)+1) (r : (k:ℝ) ≤ a+2) :
    delta a b k * normalizer a ≤ -(1/4) := by
  have hk : 8 ≤ (k:ℝ) := by linarith
  have pk : 0 < (k:ℝ) := by linarith
  have pa : 0 < a := by linarith
  have p := centerMass_pos pk
  have w : a ∈ centralWindow k := ⟨by linarith,by linarith⟩
  have z : a+b ∈ centralWindow k := ⟨by linarith,by linarith⟩
  have m := (abs_le.mp (window_tail hk w)).1
  have n := (abs_le.mp (window_tail_two hk z)).2
  have q : 327 * unitError k ≤ (1/5)*centerMass k := by
    unfold unitError
    rw [← mul_div_assoc,div_le_iff₀ pk]
    nlinarith [mul_pos (show 0 < (k:ℝ)-1635 by linarith) p]
  have d : delta a b k ≤ -(1/2)*centerMass k := by
    unfold delta
    linarith [mul_le_mul_of_nonneg_right hu p.le]
  have e := (abs_le.mp (centerMass_stability pk pa
    (abs_le.mpr ⟨by linarith,by linarith⟩))).1
  have v : 4/(k:ℝ) ≤ 1/2 := (div_le_iff₀ pk).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_right d (normalizer_pos pa).le]

theorem delta_at_far (ha : 1000000000 ≤ a) (hb : 0 < b) (l : 108/100*a ≤ (m:ℝ)) :
    -(1/a) ≤ delta a b m * normalizer a := by
  have pa : 0 < a := by linarith
  have p := log_pos (by norm_num : (1:ℝ) < 101/100)
  have t := poisson_chernoff pa _ p.le m
  have h : poissonTail a m ≤ exp (-(a/4000)) := by
    refine t.trans (exp_le_exp.mpr ?_)
    have q := one_sub_inv_le_log_of_pos (show 0 < (101:ℝ)/100 by norm_num)
    have v := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) m)
    rw [exp_log (by norm_num)]
    norm_num at v
    linarith
  have r : -exp (-(a/4000)) ≤ delta a b m := by
    unfold delta
    linarith [poissonTail_nonneg (add_pos pa hb).le (m+2)]
  linarith [mul_le_mul_of_nonneg_right r (normalizer_pos pa).le,gap_normalized ha]

def testSlope (k m : ℕ) (x y t : ℝ) :=
  delta x y k - delta x y m +
  t * ((1-y)*exp (-y) + poissonTail (x+y) (k+2) - poissonTail (x+y) (m+2))

theorem partialTest_deriv (k m : ℕ) (x t c : ℝ) :
    HasDerivAt (fun u => partialTest k m u (t*u+c)) (testSlope k m x (t*x+c) t) x := by
  let g (u : ℝ) := t*u+c
  have f : HasDerivAt g t x := by
    have z := ((hasDerivAt_id' x).const_mul t).add (hasDerivAt_const x c)
    rw [mul_one,add_zero] at z
    exact z
  have y : HasDerivAt (fun u => u+g u) (1+t) x := (hasDerivAt_id' x).add f
  have d (n : ℕ) : HasDerivAt (fun u => shiftedExcess n u (g u))
      (poissonTail (x+g x) (n+2) * (1+t) - poissonTail x n) x := by
    have v := (excess_deriv (x+g x) (n+2)).comp x y
    exact v.sub (excess_deriv x n)
  convert (((f.mul f.neg.exp).add (d k)).sub (d m)) using 1
  · rfl
  · simp only [testSlope,delta,Pi.neg_apply,g]
    ring

theorem testSlope_neg (ha : 1000000000 ≤ a) (hb : 1 ≤ b) (hu : b ≤ 13/10)
    (l : a ≤ (k:ℝ)+1) (r : (k:ℝ) ≤ a+2) (w : 108/100*a ≤ (m:ℝ))
    {t : ℝ} (pt : 0 ≤ t) (st : t*a ≤ 2) : testSlope k m a b t < 0 := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have pn := normalizer_pos pa
  have u : normalizer a ≤ a/100 := by
    have e := mul_le_mul_of_nonneg_right pi_le_four pa.le
    nlinarith [normalizer_sq a pa.le,mul_nonneg pa.le (sub_nonneg.mpr ha)]
  have q : t * normalizer a ≤ 1/50 := by
    linarith [mul_le_mul_of_nonneg_left u pt]
  have h : (1-b)*exp (-b) + poissonTail (a+b) (k+2) - poissonTail (a+b) (m+2) ≤ 1 := by
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) (exp_pos (-b)).le,
      poissonTail_le_one (add_pos pa pb).le (k+2),poissonTail_nonneg (add_pos pa pb).le (m+2)]
  have e : 1/a ≤ 1/10 := (div_le_div_iff₀ pa (by norm_num : (0:ℝ)<10)).mpr (by linarith)
  have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h pt) pn.le
  apply lt_of_mul_lt_mul_right _ pn.le
  unfold testSlope
  linarith [delta_at_center ha pb hu l r,delta_at_far ha pb w]

theorem V_affine_decreases {a₁ a₂ t c : ℝ} (ha : 1000000000 ≤ a₁) (ord : a₁ < a₂)
    (pt : 0 ≤ t) (pc : 0 ≤ c) (l : 1 ≤ t*a₁+c) (u : t*a₂+c ≤ 13/10)
    (e : cutoff a₁ (t*a₁+c) = cutoff a₂ (t*a₂+c)) :
    V a₂ (t*a₂+c) < V a₁ (t*a₁+c) := by
  have p : 0 < a₁ := by linarith
  have b : 0 < t*a₁+c := by linarith
  have hu : t*a₁+c ≤ 13/10 := by
    linarith [mul_le_mul_of_nonneg_left ord.le pt]
  have b₂ : 0 < t*a₂+c := by
    linarith [mul_le_mul_of_nonneg_left ord.le pt]
  let k := cutoff a₁ (t*a₁+c)
  have s : (k:ℝ) ≤ a₁ + (t*a₁+c) := (cutoff_bounds p b).2
  have r : a₂ < (k:ℝ)+1 := by
    unfold k
    rw [e]
    exact (cutoff_bounds (p.trans ord) b₂).1
  obtain ⟨h,ch,_⟩ := exists_crossing p b
  obtain ⟨m,dm,pm,eq⟩ := ch.minimizer p b
  have z : 11/10*a₁ < (m:ℝ)+2 := by
    by_contra! bad
    exact pm.not_ge (delta_central_negative p b hu (Nat.lt_succ_of_le dm)
      (by push_cast; linarith)).le
  have cmp := V_le_partial (p.trans ord) b₂ e.symm dm
  rw [eq]
  refine lt_of_le_of_lt cmp ?_
  obtain ⟨x,hx,w⟩ := exists_hasDerivAt_eq_slope
    (fun u => partialTest k m u (t*u+c)) (fun u => testSlope k m u (t*u+c) t) ord
    (fun y _ => (partialTest_deriv k m y t c).continuousAt.continuousWithinAt)
    (fun y _ => partialTest_deriv k m y t c)
  have lb : 1 ≤ t*x+c := by linarith [mul_le_mul_of_nonneg_left hx.1.le pt]
  have ub : t*x+c ≤ 13/10 := by linarith [mul_le_mul_of_nonneg_left hx.2.le pt]
  have f := testSlope_neg (a := x) (by linarith [hx.1]) lb ub (k := k)
    (by linarith [hx.2]) (by linarith [hx.1]) (m := m) (by linarith [hx.2]) pt (by linarith)
  rw [w,div_lt_iff₀ (sub_pos.mpr ord),zero_mul] at f
  exact sub_neg.mp f

theorem V_constant_decreases {a₁ a₂ : ℝ} (ha : 1000000000 ≤ a₁) (ord : a₁ < a₂)
    (l : 1 ≤ b) (u : b ≤ 13/10) (e : cutoff a₁ b = cutoff a₂ b) :
    V a₂ b < V a₁ b := by
  simpa only [zero_mul,zero_add] using V_affine_decreases ha ord
    (t := 0) le_rfl (c := b) (by linarith) (by simpa) (by simpa) (by simpa)

theorem V_ray_decreases {a₁ a₂ t : ℝ} (ha : 1000000000 ≤ a₁) (ord : a₁ < a₂)
    (pt : 0 ≤ t) (l : 1 ≤ t*a₁) (u : t*a₂ ≤ 13/10)
    (e : cutoff a₁ (t*a₁) = cutoff a₂ (t*a₂)) :
    V a₂ (t*a₂) < V a₁ (t*a₁) := by
  simpa only [add_zero] using V_affine_decreases ha ord pt (c := 0) le_rfl
    (by simpa) (by simpa) (by simpa)

end FinitePoissonSplitting
