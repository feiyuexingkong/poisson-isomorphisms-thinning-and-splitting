module

public import BinaryLaw

@[expose] public section

/-!
# Explicit small-intensity estimates

Both sides of the logarithmic estimate use elementary inequalities.
An explicit numerical error bound will give uniformity over actions.
-/
open Real
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts

def U (a : ℝ) := a - Real.log (1 + a)

def error (a t : ℝ) := 1 - exp (-(t * U a)) - t * pois a 2

variable {a t : ℝ}

lemma U_lower (ha : 0 ≤ a) : a^2 / (2 * (1+a)) ≤ U a := by
  let z := a - a^2 / (2 * (1+a))
  have l : 0 < 1 + a := by positivity
  have z0 : 0 ≤ z := by
    rw [show z = a - a^2 / (2 * (1+a)) from rfl,sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg a]
  have bound : 1 + a ≤ exp z := by
    refine le_trans ?_ (quadratic_le_exp_of_nonneg z0)
    rw [show 1 + z + z^2 / 2 = 1 + a + a^4 / (8 * (1+a)^2) by
      unfold z
      field_simp
      ring]
    exact le_add_of_nonneg_right (by positivity)
  have k := (Real.log_le_iff_le_exp l).mpr bound
  unfold z at k
  unfold U
  linarith

lemma U_nonneg (ha : 0 ≤ a) : 0 ≤ U a :=
  le_trans (by positivity) (U_lower ha)

lemma U_upper (ha : 0 ≤ a) : U a ≤ a^2 / 2 := by
  have h := Real.le_log_one_add_of_nonneg ha
  have p : a - a^2 / 2 ≤ 2*a / (a+2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show 0 ≤ a^3 by positivity]
  unfold U
  linarith

lemma exp_U (ha : 0 ≤ a) : exp (-U a) = exp (-a) * (1+a) := by
  rw [U,neg_sub,sub_eq_add_neg,add_comm,exp_add,exp_log (by positivity)]

lemma empty_sum (ha : 0 ≤ a) : exp (-U a) = pois a 0 + pois a 1 := by
  rw [exp_U ha,pois_zero,pois_one]
  ring

lemma pair_pos (ha : 0 < a) : 0 < pois a 2 := by rw [pois_two]; positivity

lemma pair_ratio (a t : ℝ) : (t * a / 2) * pois a 1 = t * pois a 2 := by
  rw [pois_one,pois_two]
  ring

lemma U_pair (ha : 0 ≤ a) : pois a 2 ≤ U a * exp (-U a) := by
  have h := (div_le_iff₀ (by positivity : 0 < 2 * (1+a))).mp (U_lower ha)
  have k := mul_le_mul_of_nonneg_left h (exp_pos (-a)).le
  rw [pois_two,exp_U ha]
  linarith only [k]

lemma reference_le (ha : 0 ≤ a) (lo : 0 ≤ t) (hi : t ≤ 1) :
    t * pois a 2 ≤ pois (t * U a) 1 := by
  have u := U_nonneg ha
  have e : exp (-U a) ≤ exp (-(t * U a)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_left u hi))
  rw [pois_one,mul_comm _ (t * U a),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((U_pair ha).trans (mul_le_mul_of_nonneg_left e u)) lo

lemma error_nonneg (ha : 0 ≤ a) (lo : 0 ≤ t) (hi : t ≤ 1) : 0 ≤ error a t := by
  have h := before_bound (pois_law (mul_nonneg lo (U_nonneg ha))).nonneg
    (pois_law (mul_nonneg lo (U_nonneg ha))).total 2
  simp only [before_succ,before_zero,zero_add,pois_zero] at h
  unfold error
  linarith [reference_le ha lo hi]

lemma pair_lower (ha' : a ≤ 1) : a^2 / 8 ≤ pois a 2 := by
  have e : 1 / 4 ≤ exp (-a) := by
    have h := Real.add_one_le_exp (-(1:ℝ)/2)
    have k : 1 / 4 ≤ exp (-1) := by
      rw [show (-1 : ℝ) = -1/2 + -1/2 by ring,Real.exp_add]
      nlinarith
    exact k.trans (Real.exp_le_exp.mpr (by linarith))
  rw [pois_two]
  linarith [mul_le_mul_of_nonneg_right e (sq_nonneg a)]

lemma error_upper (ha : 0 ≤ a) (ha' : a ≤ 1) (lo : 0 ≤ t) (hi : t ≤ 1) :
    error a t ≤ 4 * a * pois a 2 := by
  have k : U a - pois a 2 ≤ 4 * a * pois a 2 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (sq_nonneg a)
    have e := mul_le_mul_of_nonneg_left (pair_lower ha') ha
    have g := U_upper ha
    rw [pois_two] at e ⊢
    linarith only [h,e,g]
  have b := mul_le_mul_of_nonneg_left k lo
  have c : t * (4 * a * pois a 2) ≤ 4 * a * pois a 2 :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) ((pois_law ha).nonneg _)) hi
  unfold error
  linarith only [Real.add_one_le_exp (-(t * U a)),b,c]

lemma tail_three (ha : 0 ≤ a) : tail (pois a) 3 = error a 1 := by
  simp only [tail,before_succ,before_zero,zero_add,error,one_mul,empty_sum ha]
  ring

lemma tail_bound (ha : 0 ≤ a) (ha' : a ≤ 1) :
    tail (pois a) 3 ≤ 4 * a * pois a 2 := by
  rw [tail_three ha]
  exact error_upper ha ha' zero_le_one le_rfl

end TV
end EquivariantThinning
