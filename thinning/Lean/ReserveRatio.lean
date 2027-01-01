module

public import ResidualSize

@[expose] public section

/-!
# A uniform strict reservation inequality for every output size
-/
open Real Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Bands
open Counts TV

variable {a b x v : ℝ}

lemma ratio_initial (ha : 0 < a) (h : a ≤ 1/2) :
    3 * exp a < (a+2)^2 := by
  have p : 3 < (a+2)*(2-a) := by nlinarith only [h,ha]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2-a by linarith only [h])
  linarith only [exp_upper ha.le,mul_lt_mul_of_pos_left p (by positivity : 0 < a+2)]

lemma reserve_two (ha : 0 < a) (h : a ≤ 1/2) (hb : 0 ≤ b) (u : b ≤ U a) :
    exp a * b^2 * 3 < a^4 := by
  have q := (le_div_iff₀ (by positivity : 0 < a+2)).mpr (sharp_U ha.le)
  have t := pow_le_pow_left₀ hb (u.trans q) 2
  calc
    _ = 3 * exp a * b^2 := by ring
    _ ≤ 3 * exp a * (a^2/(a+2))^2 := mul_le_mul_of_nonneg_left t (by positivity)
    _ < (a+2)^2 * (a^2/(a+2))^2 := mul_lt_mul_of_pos_right (ratio_initial ha h) (by positivity)
    _ = a^4 := by field_simp

lemma reserve_all (ha : 0 < a) (h : a ≤ 1/2) (hb : 0 ≤ b) (u : b ≤ U a)
    (l : a ≤ v) (n : ℕ) (hn : 2 ≤ n) :
    exp a * b^n * (n + 1 : ℝ) < a^(n+1)*v := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num
    exact (reserve_two ha h hb u).trans_le (by
      linarith only [mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ a^3)])
  | succ n _ ih =>
    have low : b ≤ a/2 := (u.trans (U_upper ha.le)).trans (by nlinarith)
    have step : b * ((n:ℝ)+1+1) ≤ a * ((n:ℝ)+1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [pow_succ b,Nat.cast_succ,pow_succ a (n+1)]
    calc
      _ = (exp a * b^n) * (b * ((n:ℝ)+1+1)) := by ring
      _ ≤ (exp a * b^n) * (a * ((n:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left step (by positivity)
      _ = (exp a * b^n * ((n:ℝ)+1))*a := by ring
      _ < _ := by linarith only [mul_lt_mul_of_pos_right ih ha]

theorem reserve (ha : 0 < a) (h : a ≤ 1/2) (hb : 0 ≤ b) (u : b ≤ U a)
    (l : a ≤ v) (n : ℕ) (hn : 2 ≤ n) {i : ℕ} (hi : i ≤ n) :
    exp (-b) * (b*v)^n * (i + 1 : ℝ) < exp (-a) * (a*v)^(n+1) := by
  have pv := ha.trans_le l
  have t := mul_lt_mul_of_pos_left (reserve_all ha h hb u l n hn)
    (show 0 < exp (-a) * v^n by positivity)
  have z : exp (-a) * v^n * (exp a * b^n * (n+1 : ℝ)) = (b*v)^n * (n+1:ℝ) := by
    rw [mul_pow]
    have k : exp (-a)*exp a = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
    linear_combination (v^n * b^n * (n+1:ℝ)) * k
  rw [z] at t
  have w := exp_le_exp.mpr (show -b ≤ 0 by linarith only [hb])
  rw [exp_zero] at w
  refine lt_of_le_of_lt (mul_le_mul (mul_le_of_le_one_left (by positivity) w)
    (add_le_add_left (by exact_mod_cast hi : (i:ℝ) ≤ n) 1) (by positivity) (by positivity)) ?_
  rw [mul_pow a v,pow_succ v]
  linarith only [t]

end Tori.Bands
end EquivariantThinning
