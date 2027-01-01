module

public import Center

@[expose] public section

/-!
# From integer means to an entire central window

All error estimates are relative to the atom at the integer mean k.
For fixed distance ≤ 4, the absolute error is bounded by a constant
times that atom divided by k.
-/
open Real Set
noncomputable section
namespace FinitePoissonSplitting

variable {l u x y c : ℝ} {k : ℕ}

theorem deriv_bound {f f' : ℝ → ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u)
    (hd : ∀ t ∈ Icc l u, HasDerivAt f (f' t) t)
    (h : ∀ t ∈ Icc l u, |f' t| ≤ c) :
    |f x - f y| ≤ |x-y| * c := by
  have w (a b : ℝ) (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hab : a ≤ b) :
      |f b - f a| ≤ |b-a| * c := by
    rcases hab.eq_or_lt with rfl|lt
    · simp
    have sub : Icc a b ⊆ Icc l u := Icc_subset_Icc ha.1 hb.2
    obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f f' lt
      (fun x h => (hd x (sub h)).continuousAt.continuousWithinAt)
      (fun x h => hd x (sub (Ioo_subset_Icc_self h)))
    rw [eq_div_iff (sub_pos.mpr lt).ne'] at e
    rw [← e, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (h t (sub (Ioo_subset_Icc_self ht))) (abs_nonneg _)
  rcases le_total y x with g|g
  · exact w y x hy hx g
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact w x y hx hy g

def centralWindow (k : ℕ) := Icc ((k:ℝ)-4) ((k:ℝ)+4)
def unitError (k : ℕ) := centerMass k / k

theorem center_mem (k : ℕ) : (k:ℝ) ∈ centralWindow k :=
  ⟨by linarith,by linarith⟩

theorem window_dist (hx : x ∈ centralWindow k) : |x - k| ≤ 4 :=
  abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem window_pos (hk : 8 ≤ (k:ℝ)) (hx : x ∈ centralWindow k) : 0 < x := by
  linarith [hx.1]

theorem unitError_pos (hk : 0 < (k:ℝ)) : 0 < unitError k := div_pos (centerMass_pos hk) hk

theorem window_mass (hk : 8 ≤ (k:ℝ)) (hx : x ∈ centralWindow k) :
    |mass x k - centerMass k| ≤ 32 * unitError k := by
  have p : 0 < (k:ℝ) := by linarith
  have q : 0 < unitError k := unitError_pos p
  have h := deriv_bound hx (center_mem k)
    (f := fun t => mass t k) (f' := fun t => ((k:ℝ)-t)/t*mass t k) (c := 8*unitError k)
    (fun t ht => mass_rate_deriv (window_pos hk ht) k)
  have m (t : ℝ) (ht : t ∈ centralWindow k) : |((k:ℝ)-t)/t*mass t k| ≤ 8*unitError k := by
    have pt := window_pos hk ht
    have r : |(k:ℝ)-t|/t ≤ 8/k := by
      rw [div_le_div_iff₀ pt p, abs_sub_comm]
      linarith [mul_le_mul_of_nonneg_right (window_dist ht) p.le,ht.1]
    rw [abs_mul,abs_div,abs_of_pos pt,abs_of_pos (mass_pos pt k),
      unitError, ← mul_div_assoc, ← div_mul_eq_mul_div]
    exact mul_le_mul r (mass_rate_max pt p) (mass_nonneg pt.le _) (by positivity)
  exact (h m).trans (by nlinarith [mul_le_mul_of_nonneg_right (window_dist hx) q.le])

theorem window_tail_one (hk : 8 ≤ (k:ℝ)) (hx : x ∈ centralWindow k) :
    |poissonTail x (k+1) - (1/2 + (x-k-2/3) * centerMass k)| ≤ 129 * unitError k := by
  let f (y : ℝ) := poissonTail y (k+1) - y * centerMass k
  let g (y : ℝ) := mass y k - centerMass k
  have p : 0 < (k:ℝ) := by linarith
  have d (t : ℝ) (_ : t ∈ centralWindow k) : HasDerivAt f (g t) t := by
    have h := (poissonTail_deriv t k).sub ((hasDerivAt_id' t).mul_const (centerMass k))
    rw [one_mul] at h
    exact h
  have a := deriv_bound (f := f) (f' := g) (c := 32 * unitError k)
    hx (center_mem k) d (fun _ ht => window_mass hk ht)
  have b := a.trans (mul_le_mul_of_nonneg_right (window_dist hx)
    (mul_nonneg (by norm_num) (unitError_pos p).le))
  have h : |poissonTail k k - 1/2 - centerMass k / 3| ≤ unitError k := centerError_bound p
  have e : poissonTail k k = centerMass k + poissonTail k (k+1) := poissonTail_succ _ _
  unfold f at b
  rw [abs_le] at b h ⊢
  constructor <;> linarith

theorem window_tail (hk : 8 ≤ (k:ℝ)) (hx : x ∈ centralWindow k) :
    |poissonTail x k - (1/2 + (x-k+1/3) * centerMass k)| ≤ 161 * unitError k := by
  have h := window_tail_one hk hx
  have m := window_mass hk hx
  rw [abs_le] at h m ⊢
  constructor <;> linarith [poissonTail_succ x k]

theorem window_tail_two (hk : 8 ≤ (k:ℝ)) (hx : x ∈ centralWindow k) :
    |poissonTail x (k+2) - (1/2 + (x-k-5/3) * centerMass k)| ≤ 166 * unitError k := by
  have p : 0 < (k:ℝ) := by linarith
  have px := window_pos hk hx
  have e : mass x (k+1) - mass x k = ((x-k-1)/(k+1))*mass x k := by
    field_simp
    linarith [mass_succ x k]
  have m : |mass x (k+1) - mass x k| ≤ 5 * unitError k := by
    rw [e, abs_mul, abs_div, abs_of_pos (mass_pos px _), abs_of_pos (by positivity : 0 < (k:ℝ)+1),
      unitError, ← mul_div_assoc, ← div_mul_eq_mul_div]
    apply mul_le_mul _ (mass_rate_max px p) (mass_nonneg px.le _) (by positivity)
    exact div_le_div₀ (by norm_num) (abs_le.mpr
      ⟨by linarith [hx.1],by linarith [hx.2]⟩) p (by linarith)
  have v := window_tail_one hk hx
  have h := window_mass hk hx
  rw [abs_le] at m v h ⊢
  constructor <;> linarith [poissonTail_succ x (k+1)]

def localPrimitive (k : ℕ) (x : ℝ) :=
  x/2 + ((x-k)^2/2 + x/3) * centerMass k

theorem localPrimitive_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (localPrimitive k) (1/2 + (x-k+1/3)*centerMass k) x := by
  have a := (hasDerivAt_id' x).sub (hasDerivAt_const x (k:ℝ))
  have d := ((hasDerivAt_id' x).div_const 2).add
    ((((a.pow 2).div_const 2).add ((hasDerivAt_id' x).div_const 3)).mul_const (centerMass k))
  convert d using 1
  · rfl
  · simp only [Nat.cast_ofNat, show 2-1 = (1:ℕ) by norm_num, Pi.sub_apply, pow_one]
    ring

theorem window_excess (hk : 8 ≤ (k:ℝ)) (hx : x ∈ centralWindow k)
    (hy : y ∈ centralWindow k) :
    |excess x k - excess y k - (localPrimitive k x - localPrimitive k y)| ≤
      1288 * unitError k := by
  have w := deriv_bound (f := fun t => excess t k - localPrimitive k t)
    (f' := fun t => poissonTail t k - (1/2 + (t-k+1/3) * centerMass k))
    (c := 161 * unitError k) hx hy
    (fun t _ => (excess_deriv t k).sub (localPrimitive_deriv k t))
    (fun _ ht => window_tail hk ht)
  have d : |x-y| ≤ 8 := abs_le.mpr
    ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩
  have e := w.trans (mul_le_mul_of_nonneg_right d
    (mul_nonneg (by norm_num) (unitError_pos (show 0 < (k:ℝ) by linarith)).le))
  rw [abs_le] at e ⊢
  constructor <;> linarith

/-- The expansion before replacing the integer K by κ minus its fractional part. -/
theorem D_center (ha : 10 ≤ x) (hb : 0 < y) (hu : y ≤ 3) :
    let k := cutoff x y
    |D x y - (thresholdFn y +
      ((y-2)*(x-k) + y/3 + y^2/2 - 2*y + 7/3) * centerMass k)| ≤
      1583 * unitError k := by
  let k := cutoff x y
  have h : x < (k:ℝ) + 1 ∧ (k:ℝ) ≤ x+y := cutoff_bounds (by linarith) hb
  have hk : 8 ≤ (k:ℝ) := by linarith
  have hx : x ∈ centralWindow k := ⟨by linarith,by linarith⟩
  have hz : x+y ∈ centralWindow k := ⟨by linarith,by linarith⟩
  have e := window_excess hk hz hx
  have p := window_tail_one hk hz
  have q := window_tail_two hk hz
  change |excess (x+y) k - excess x k - poissonTail (x+y) (k+1) -
      poissonTail (x+y) (k+2) + y * exp (-y) - (thresholdFn y +
      ((y-2)*(x-k) + y/3 + y^2/2 - 2*y + 7/3) * centerMass k)| ≤
      1583 * unitError k
  unfold thresholdFn
  unfold localPrimitive at e
  rw [abs_le] at e p q ⊢
  constructor <;> linarith

end FinitePoissonSplitting
