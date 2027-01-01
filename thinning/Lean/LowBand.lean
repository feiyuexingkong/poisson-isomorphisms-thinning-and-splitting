module

public import SmallIntensity

@[expose] public section

/-!
# Unrestricted thinning at low intensity

An elementary shifted tail comparison gives the exact unrestricted
interval, including both endpoints.
-/
open Real MeasureTheory Set IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts

variable {a b t : ℝ}

lemma U_pos (ha : 0 < a) : 0 < U a :=
  lt_of_lt_of_le (by positivity) (U_lower ha.le)

lemma U_lt_self (ha : 0 < a) : U a < a :=
  sub_lt_self _ (Real.log_pos (by linarith))

lemma low_single (ha : 0 < a) (ha' : a ≤ 1) (lt : b < a) : pois b 1 < pois a 1 := by
  have h := Real.add_one_lt_exp (show b-a ≠ 0 by linarith)
  have k : b ≤ a * (b-a+1) := by nlinarith
  have x := k.trans_lt (mul_lt_mul_of_pos_left h ha)
  rw [pois_one,pois_one,show exp (-a) = exp (-b) * exp (b-a) by
    rw [← exp_add,show -b + (b-a) = -a by ring]]
  linarith only [mul_lt_mul_of_pos_left x (exp_pos (-b))]

lemma low_excess (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ b) (lt : b < a)
    (n : ℕ) (hn : 1 ≤ n) : pois b n < pois a n := by
  have e := low_single ha ha' lt
  rw [pois_one,pois_one] at e
  rcases n with _|n
  · omega
  rw [pois,pois,pow_succ,pow_succ]
  refine div_lt_div_of_pos_right ?_ (Nat.cast_pos.mpr (Nat.factorial_pos _))
  rw [← mul_assoc,← mul_assoc,mul_right_comm (exp (-b)),mul_right_comm (exp (-a))]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb lt.le n) (by positivity))
    (mul_lt_mul_of_pos_right e (by positivity))

lemma mass_upper_low (ha : a ≤ 1) (hb : 0 ≤ b) :
    exp (-b) ≤ exp (-a) * 3 := by
  have e : exp 1 ≤ 3 := by
    have h := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)
    apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 3)).mp
    norm_num at h
    exact h
  have h : exp (a-b) ≤ 3 := (exp_le_exp.mpr (by linarith)).trans e
  have l := mul_le_mul_of_nonneg_left h (exp_pos (-a)).le
  rwa [← exp_add,show -a+(a-b) = -b by ring] at l

lemma ratio_low (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hu : b ≤ U a)
    (n : ℕ) (hn : 2 ≤ n) :
    3 * b^n * (n + 1 : ℝ) ≤ a^(n+1) := by
  have bound : b * (a+2) ≤ a^2 := by
    have h := (div_le_iff₀ (by positivity : 0 < a+2)).mp (le_log_one_add_of_nonneg ha.le)
    unfold U at hu
    nlinarith
  induction n, hn using Nat.le_induction with
  | base =>
    have e : 9*a ≤ (a+2)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ 4-a by linarith)]
    have k := pow_le_pow_left₀ (by positivity) bound 2
    have z := (mul_le_mul_of_nonneg_right e (sq_nonneg b)).trans
      (show (a+2)^2 * b^2 ≤ (a^2)^2 by linarith only [k])
    norm_num
    apply le_of_mul_le_mul_left _ ha
    linarith only [z]
  | succ n _ h =>
    have l : b ≤ a/2 := (hu.trans (U_upper ha.le)).trans (by nlinarith)
    have q : b * ((n:ℝ)+1+1) ≤ a * ((n:ℝ)+1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [pow_succ b,Nat.cast_succ,pow_succ a (n+1)]
    calc
      _ = (3 * b^n) * (b * ((n:ℝ)+1+1)) := by ring
      _ ≤ (3 * b^n) * (a * ((n:ℝ)+1)) := mul_le_mul_of_nonneg_left q (by positivity)
      _ = (3 * b^n * ((n:ℝ)+1)) * a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h ha.le

lemma shifted_low (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hu : b ≤ U a)
    (n : ℕ) (hn : 2 ≤ n) : pois b n ≤ pois a (n+1) := by
  have p : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [pois,pois,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    div_le_div_iff₀ p (by positivity)]
  have h := mul_le_mul_of_nonneg_right (mass_upper_low ha' hb)
    (show 0 ≤ b^n * (((n:ℝ)+1)*n.factorial) by positivity)
  have l := mul_le_mul_of_nonneg_left (ratio_low ha ha' hb hu n hn)
    (show 0 ≤ exp (-a) * n.factorial by positivity)
  linarith only [h,l]

theorem low_criterion (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ b) (lt : b < a) :
    Criterion (pois a) (pois b) 0 ↔ b ≤ U a := by
  have e : pois a 0 + excess (pois a) (pois b) 1 + 0 * excess (pois a) (pois b) 2 ≤
      pois b 0 ↔ b ≤ U a := by
    rw [zero_mul,add_zero,excess,ite_eq_left (low_single ha ha' lt),
      ← empty_sum ha.le,pois_zero,exp_le_exp,neg_le_neg_iff]
  refine ⟨fun h => e.mp h.empty,fun hu => ⟨?_,e.mpr hu⟩⟩
  intro j hj
  have p := (hasSum_nat_add_iff' (j+1+1)).mpr (pois_law ha.le).total
  have q := (hasSum_nat_add_iff' (j+1)).mpr (pois_law hb).total
  have h (n : ℕ) : pois b (n+(j+1)) ≤ pois a (n+(j+1+1)) :=
    shifted_low ha ha' hb hu _ (by omega)
  have l := hasSum_le h q p
  rw [excess,ite_eq_left (low_excess ha ha' hb lt _ (by omega)),← before_succ]
  unfold before
  linarith only [l]

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem low_band (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ b) (lt : b < a) :
    Feasible ν ∅ (pois a) (pois b) ↔ b ≤ U a := by
  rw [unrestricted_iff (pois_law ha.le) (pois_law hb),low_criterion ha ha' hb lt]

end TV
end EquivariantThinning
