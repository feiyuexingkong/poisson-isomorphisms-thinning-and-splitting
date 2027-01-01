module

public import LowPlan

@[expose] public section

/-! # The allocation coefficients of the first five layers -/
open Real PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Arms

variable {a b t : ℝ}

def frac (a b : ℝ) := w a b / p a b
def rho (a b : ℝ) := frac a b / (2*x a b*y a b)
def diff (a b : ℝ) := 1/x a b - 1/y a b
def charge (a b : ℝ) := d a b / frac a b
def tilt (a b : ℝ) := d a b * diff a b / 2
def price (a b : ℝ) := p a b - charge a b
def gain (a b : ℝ) := w a b - d a b
def stake (a b : ℝ) := P a b 3 - e a b
def pool (a b : ℝ) := 3*stake a b - 2*price a b*rho a b

def h10 (a b : ℝ) := (stake a b*x a b - gain a b) / (x a b * pool a b)
def h01 (a b : ℝ) := (stake a b*y a b - gain a b) / (y a b * pool a b)

namespace Band

variable (s : Band a b t)
include s

lemma frac_min : 3/40 ≤ frac a b :=
  (le_div_iff₀ s.pp).mpr (by linarith [s.p_high,s.w_l])

lemma frac_max : frac a b ≤ 3/20 :=
  (div_le_iff₀ s.pp).mpr (by linarith [s.p_low,s.w_h])

lemma pf : 0 < frac a b := by linarith [s.frac_min]

lemma denom : 3/10 ≤ 2*x a b*y a b := by
  linarith [mul_le_mul s.x_low s.yl (by norm_num) s.px.le]

lemma rho_lo : 0 < rho a b := div_pos s.pf (by linarith [s.denom])

lemma rho_hi : rho a b ≤ 1/2 :=
  (div_le_iff₀ (show 0 < 2*x a b*y a b by linarith [s.denom])).mpr
    (by linarith [s.frac_max,s.denom])

lemma rho_le : rho a b ≤ 1 := by linarith [s.rho_hi]

lemma frac_eq : 2*rho a b*x a b*y a b = frac a b := by
  rw [rho]
  have u := s.px
  have v := s.py
  field_simp

lemma w_eq : p a b * frac a b = w a b := mul_div_cancel₀ _ s.pp.ne'

lemma diff_lo : 0 ≤ diff a b := sub_nonneg.mpr
  (one_div_le_one_div_of_le s.px (by linarith [s.xu,s.yl]))

lemma diff_hi : diff a b ≤ 5 := by
  have h : 1 / x a b ≤ 5 := (div_le_iff₀ s.px).mpr (by linarith [s.x_low])
  rw [diff]
  linarith [one_div_pos.mpr s.py]

lemma charge_lo : 0 ≤ charge a b := div_nonneg (d_nonneg _ _) s.pf.le

lemma charge_hi : charge a b ≤ 1/500 :=
  (div_le_iff₀ s.pf).mpr (by linarith [s.tiny,s.frac_min])

lemma tilt_lo : 0 ≤ tilt a b := div_nonneg (mul_nonneg (d_nonneg _ _) s.diff_lo) (by norm_num)

lemma tilt_hi : tilt a b ≤ 1/4000 := by
  rw [tilt]
  linarith [mul_le_mul_of_nonneg_left s.diff_hi (d_nonneg a b),s.tiny]

lemma charge_eq : charge a b * frac a b = d a b := div_mul_cancel₀ _ s.pf.ne'

lemma price_lo : 0 ≤ price a b := by
  rw [price]
  linarith [s.p_low,s.charge_hi]

lemma price_hi : price a b ≤ p a b := sub_le_self _ s.charge_lo

lemma gain_lo : 0 ≤ gain a b := sub_nonneg.mpr (by linarith [s.tiny,s.w_l])

lemma gain_hi : gain a b ≤ 47/100 := (sub_le_self _ (d_nonneg _ _)).trans s.w_h

lemma gain_eq : price a b * frac a b = gain a b := by
  rw [price,sub_mul,s.w_eq,s.charge_eq,gain]

lemma stake_min : 12/5 ≤ stake a b := by
  rw [stake]
  linarith [s.third,s.e_bound]

lemma price_stake : 3*stake a b - 2*price a b ≥ 0 := by
  rw [stake]
  have u : (a+b)*p a b = 3*P a b 3 := by norm_num [p_eq,P,expTerm,Nat.factorial]; ring
  linarith [mul_le_mul_of_nonneg_right s.l0 s.pp.le,s.p_low,s.e_bound,s.price_hi]

lemma pool_min : stake a b ≤ pool a b := by
  rw [pool]
  linarith [mul_le_mul s.price_hi s.rho_hi s.rho_lo.le s.pp.le,s.p_high,s.stake_min]

lemma pool_pos : 0 < pool a b := by linarith [s.pool_min,s.stake_min]

lemma h_range {z : ℝ} (hz : 22/100 ≤ z) :
    0 ≤ (stake a b*z-gain a b)/(z*pool a b) ∧
    (stake a b*z-gain a b)/(z*pool a b) ≤ 1 := by
  have p : 0 < z := by linarith
  have q := mul_pos p s.pool_pos
  have v := mul_le_mul s.stake_min hz (by norm_num) (by linarith [s.stake_min])
  refine ⟨div_nonneg (by linarith [s.gain_hi]) q.le,(div_le_iff₀ q).mpr ?_⟩
  linarith [s.gain_lo,mul_le_mul_of_nonneg_left s.pool_min p.le]

lemma range10 : 0 ≤ h10 a b ∧ h10 a b ≤ 1 := s.h_range s.x_low
lemma range01 : 0 ≤ h01 a b ∧ h01 a b ≤ 1 := s.h_range (by linarith [s.yl])

lemma paid10 : x a b * pool a b * h10 a b = stake a b*x a b-gain a b :=
  mul_div_cancel₀ _ (mul_pos s.px s.pool_pos).ne'

lemma paid01 : y a b * pool a b * h01 a b = stake a b*y a b-gain a b :=
  mul_div_cancel₀ _ (mul_pos s.py s.pool_pos).ne'

lemma pair_tilt : rho a b * (y a b-x a b) = frac a b * diff a b / 2 := by
  rw [← s.frac_eq,diff]
  have u := s.px
  have v := s.py
  field_simp

omit s in
lemma lower_bias : w a b * diff a b + c a b = (a+b) - w a b / y a b := by
  rw [diff,c]
  ring

end Band
end Minimum
end FinitePoissonSplitting
