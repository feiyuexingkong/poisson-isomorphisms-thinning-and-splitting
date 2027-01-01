module

public import LowBand

@[expose] public section

/-!
# A direct bound for hitting a prescribed circle
-/
open Real Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Bands
open Counts TV

variable {a b x v : ℝ}

lemma sharp_U (ha : 0 ≤ a) : U a * (a+2) ≤ a^2 := by
  have h := (div_le_iff₀ (by positivity : 0 < a+2)).mp (le_log_one_add_of_nonneg ha)
  unfold U
  nlinarith only [h]

lemma exp_upper (ha : 0 ≤ a) : exp a * (2-a) ≤ 2+a := by
  have t : 0 ≤ exp a - 1 := by linarith [add_one_le_exp a]
  have u := (div_le_iff₀ (by positivity : 0 < (exp a - 1) + 2)).mp
    (le_log_one_add_of_nonneg t)
  rw [show 1 + (exp a - 1) = exp a by ring,log_exp] at u
  linarith only [u]

lemma exp_half (h : a ≤ 1/2) : exp a ≤ 5/3 := by
  have p := exp_upper (show 0 ≤ (1:ℝ)/2 by norm_num)
  linarith only [p,exp_le_exp.mpr h]

lemma exp_strict (ha : 0 < a) (h : a < 1) : exp a < (1+a)*(1+a^2/2) := by
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2-a by linarith)
  have p : 0 < a^3 * (1-a) := mul_pos (by positivity) (sub_pos.mpr h)
  linarith only [p,exp_upper ha.le]

lemma one_sub_exp (hx : 0 ≤ x) : (1 - exp (-x)) * (1+x/2) ≤ x := by
  have h := mul_le_mul_of_nonneg_left (exp_upper hx) (exp_pos (-x)).le
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero] at h
  linarith only [h]

/-- For x = λ/m, the condition λ² ≤ x is just mλ ≤ 1.
The bound controls the probability of hitting a specified component. -/
lemma hit_strict (ha : 0 < a) (h : a < 1) (l : a^2 ≤ x) :
    1 - exp (-x) < exp (-a) * x * (1+a) := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) l
  have p := (exp_strict ha h).trans_le
    (mul_le_mul_of_nonneg_left (by linarith only [l] : 1+a^2/2 ≤ 1+x/2) (by positivity))
  have q := mul_lt_mul_of_pos_left p (show 0 < exp (-a) * x by positivity)
  rw [mul_right_comm (exp (-a)) x,← exp_add,neg_add_cancel,exp_zero] at q
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1+x/2 by positivity)
  linarith only [one_sub_exp hx.le,q]

end Tori.Bands
end EquivariantThinning
