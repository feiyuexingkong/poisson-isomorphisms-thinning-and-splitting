module

public import PoissonTails

@[expose] public section

/-!
# Elementary Poisson median and concentration bounds

A pairing about k − 1/2 puts at least half the mass on k and above
when the rate is at least k. The window argument bounds every atom
with sufficiently large index, uniformly over the rate.
-/
open Real Set
noncomputable section
namespace FinitePoissonSplitting

variable {a b : ℝ} {k d : ℕ}

theorem mass_pair (ha : 0 < a) (hk : (k:ℝ) ≤ a) (j : ℕ) (hj : j < k) :
    mass a (k-1-j) ≤ mass a (j+k) := by
  induction j with
  | zero =>
    rw [Nat.sub_zero, zero_add]
    have h := mass_succ a (k-1)
    rw [Nat.sub_add_cancel (by omega), Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at h
    exact le_of_mul_le_mul_left (h.symm.le.trans
      (mul_le_mul_of_nonneg_right hk (mass_nonneg ha.le _))) ha
  | succ j ih =>
    specialize ih (by omega)
    let t := k-1-(j+1)
    have eq : t+1 = k-1-j := by unfold t; omega
    have l := mass_succ a t
    rw [eq, show (t:ℝ)+1 = k-1-j by
      rw [← Nat.cast_add_one, eq, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]]
      at l
    have r := mass_succ a (j+k)
    rw [Nat.cast_add] at r
    have z : (k-1-j : ℝ) * (j+k+1) ≤ a*a := by
      nlinarith [sq_nonneg ((j:ℝ)+1), mul_self_le_mul_self (Nat.cast_nonneg _) hk]
    have hi := mul_le_mul_of_nonneg_left ih
      (show 0 ≤ (k:ℝ)-1-j by
        have jj : (j:ℝ)+1 < k := by exact_mod_cast hj
        linarith)
    rw [Nat.add_right_comm j 1 k]
    apply le_of_mul_le_mul_left _ ha
    apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)+k+1 by positivity)
    change a * mass a t * _ ≤ _
    rw [← l, mul_assoc a, mul_comm (mass a (j+k+1)), r]
    exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans (by
      rw [mul_right_comm, ← mul_assoc a]
      exact mul_le_mul_of_nonneg_right z (mass_nonneg ha.le _))

theorem poissonTail_half (ha : 0 < a) (hk : (k:ℝ) ≤ a) :
    1/2 ≤ poissonTail a k := by
  have h : ∑ i ∈ Finset.range k, mass a i ≤ poissonTail a k := by
    rw [← Finset.sum_range_reflect]
    exact (Finset.sum_le_sum fun j hj => mass_pair ha hk j (Finset.mem_range.mp hj)).trans
      ((mass_tail_summable a k).sum_le_tsum _ (fun _ _ => mass_nonneg ha.le _))
  linarith [poissonTail_finite a k]

theorem mass_rate_max (ha : 0 < a) (hk : 0 < (k : ℝ)) :
    mass a k ≤ mass k k := by
  have h := pow_le_pow_left₀ (div_pos ha hk).le
    (show a/k ≤ exp (a/k-1) by linarith [add_one_le_exp (a/k-1)]) k
  rw [div_pow, ← exp_natCast_mul, show (k:ℝ)*(a/k-1) = a-k by field_simp, exp_sub] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  unfold mass
  rw [exp_neg, exp_neg, ← div_eq_inv_mul, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (by linarith)) (by positivity)

theorem mass_window (hk : 0 < (k:ℝ)) (hd : (d:ℝ)^2 ≤ k) (j : ℕ) (hj : j ≤ d) :
    mass k k ≤ exp 1 * mass k (j+k) := by
  have step (i : ℕ) (hi : i < d) :
      mass k (i+k) ≤ exp (d/k) * mass k (i+k+1) := by
    have a := mul_le_mul_of_nonneg_right (add_one_le_exp ((d:ℝ)/k)) hk.le
    rw [add_mul, div_mul_cancel₀ _ hk.ne'] at a
    have h : (i:ℝ)+1 ≤ d := by exact_mod_cast hi
    apply le_of_mul_le_mul_left _ hk
    rw [← mass_succ, Nat.cast_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (mass_nonneg hk.le _)
  have bound (i : ℕ) (hi : i ≤ d) : mass k k ≤ exp (d/k)^i * mass k (i+k) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Nat.add_right_comm i 1 k, mul_assoc]
      exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left (step i hi) (by positivity))
  refine (bound j hj).trans (mul_le_mul_of_nonneg_right ?_ (mass_nonneg hk.le _))
  rw [← exp_natCast_mul, exp_le_exp, ← mul_div_assoc, div_le_iff₀ hk]
  have h : (j:ℝ) ≤ d := by exact_mod_cast hj
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) d)]

theorem mass_uniform_bound (ha : 0 < a) (hd : 0 < (d:ℝ)) (hk : (d:ℝ)^2 ≤ k) :
    mass a k ≤ exp 1 / d := by
  have pk : 0 < (k:ℝ) := (sq_pos_of_pos hd).trans_le hk
  have h : ∑ _j ∈ Finset.range d, mass k k ≤
      ∑ j ∈ Finset.range d, exp 1 * mass k (j+k) := by
    exact Finset.sum_le_sum fun j hj => mass_window pk hk _ (Finset.mem_range.mp hj).le
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h
  have t := ((mass_tail_summable k k).sum_le_tsum (Finset.range d)
    (fun _ _ => mass_nonneg pk.le _)).trans (poissonTail_le_one pk.le k)
  have w := h.trans (mul_le_mul_of_nonneg_left t (exp_pos _).le)
  rw [mul_one, mul_comm] at w
  exact (mass_rate_max ha pk).trans ((le_div_iff₀ hd).mpr w)

theorem cutoff_bounds (ha : 0 < a) (hb : 0 < b) :
    a < (cutoff a b:ℝ) + 1 ∧ (cutoff a b:ℝ) ≤ a + b := by
  have hp : 1 < 1+b/a := by linarith [div_pos hb ha]
  have hl := log_pos hp
  have l := log_le_sub_one_of_pos (zero_lt_one.trans hp)
  have u := one_sub_inv_le_log_of_pos (zero_lt_one.trans hp)
  have lo : a ≤ b / log (1+b/a) := by
    apply (le_div_iff₀ hl).mpr
    have t := mul_le_mul_of_nonneg_left l ha.le
    rw [add_sub_cancel_left, mul_div_cancel₀ _ ha.ne'] at t
    exact t
  have hi : b / log (1+b/a) ≤ a+b := by
    apply (div_le_iff₀ hl).mpr
    have e : (a+b) * (1-(1+b/a)⁻¹) = b := by field_simp; ring
    exact e.ge.trans (mul_le_mul_of_nonneg_left u (add_pos ha hb).le)
  exact ⟨lo.trans_lt (Nat.lt_floor_add_one _), (Nat.floor_le (div_pos hb hl).le).trans hi⟩

end FinitePoissonSplitting
