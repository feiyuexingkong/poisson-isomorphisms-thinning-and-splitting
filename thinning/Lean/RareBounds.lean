module

public import FirstObstruction

@[expose] public section

/-!
# Quantitative estimates on the low-intensity window
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]
open Family Counts TV CircleRows
namespace Density
variable (D : Density)

open Real
variable {a b : ℝ}

structure Window (a b : ℝ) : Prop where
  pos : 0 < a
  small : a ≤ 1
  lo : 0 ≤ b
  hi : b ≤ U a

namespace Window
variable (w : Window a b)
include w

lemma lt : b < a := w.hi.trans_lt (U_lt_self w.pos)

lemma empty : pois a 0 + pois a 1 ≤ pois b 0 := by
  rw [← empty_sum w.pos.le,pois_zero,exp_le_exp,neg_le_neg_iff]
  exact w.hi

lemma positive (hn : 1 ≤ n) : pois b n < pois a n :=
  low_excess w.pos w.small w.lo w.lt _ hn

lemma capped (hn : 1 ≤ n) :
    exp (-b) * b^n ≤ exp (-a) * (1+a) * (U a)^n := by
  rw [← exp_U w.pos.le]
  have h : pois b n ≤ pois (U a) n := by
    rcases w.hi.eq_or_lt with e|e
    · rw [e]
    exact (low_excess (U_pos w.pos) ((U_lt_self w.pos).le.trans w.small) w.lo e _ hn).le
  rw [pois,pois,div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (Nat.factorial_pos _))] at h
  exact h

lemma single : 3 * pois b 1 ≤ 2 * pois a 1 := by
  have m := w.capped (show 1 ≤ 1 from le_rfl)
  rw [pow_one,pow_one] at m
  have q : 3 * (1+a) * U a ≤ 2 * a := by
    have k : 3 * (1+a) * a^2 ≤ 2 * a * (a+2) := by
      have l : 3 * (1+a) * a ≤ 2 * (a+2) := by nlinarith only [w.pos,w.small]
      linarith only [mul_le_mul_of_nonneg_right l w.pos.le]
    apply le_of_mul_le_mul_right _ (show 0 < a+2 by linarith only [w.pos])
    linarith only [k,mul_le_mul_of_nonneg_left (Bands.sharp_U w.pos.le)
      (show 0 ≤ 3 * (1+a) by linarith only [w.pos])]
  rw [pois_one,pois_one]
  linarith only [m,mul_le_mul_of_nonneg_left q (exp_pos (-a)).le]

end Window

lemma center_low (d : D.a ≤ 1/4) : 3/4 ≤ D.c := by unfold c; linarith only [d]

lemma leaf_low (d : D.a ≤ 1/4) (p : ℕ) [Fact p.Prime] : D.a / p ≤ 1/4 := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact (div_le_self D.lo.le h).trans d

lemma orbit_mass (d : D.a ≤ 1/4) (i : L p) :
    D.a / p ≤ (D.model p).w i := by
  cases i with
  | none => exact le_trans (D.leaf_low d _) (le_trans (by norm_num) (D.center_low d))
  | some => exact le_rfl

lemma rare_lt_single (d : D.a ≤ 1/4) (w : Window a b) (p : ℕ) [Fact p.Prime] :
    D.r p * pois a p ≤ D.a / p * (pois a 1 - pois b 1) := by
  have q : 0 < D.a / p := div_pos D.lo (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  have m := D.leaf_low d p
  let t := D.a / p * a
  have lo : 0 ≤ t := mul_nonneg q.le w.pos.le
  have hi : t ≤ 1/4 := (mul_le_of_le_one_right q.le w.small).trans m
  have u : t^p ≤ t^2 := pow_le_pow_of_le_one lo (by linarith only [hi]) (Fact.out : p.Prime).two_le
  have z : t^p ≤ t/4 := by nlinarith only [u,mul_le_mul_of_nonneg_left hi lo]
  have e : D.a * a / p = t := by unfold t; ring
  have h := w.single
  rw [pois_one a] at h
  rw [← D.E_prob _ w.pos.le,E,stratum_prob _ w.pos.le,rare_mass,e,pois_one a]
  have j := mul_le_mul_of_nonneg_left z (exp_pos (-a)).le
  unfold t at j
  linarith only [j,mul_le_mul_of_nonneg_left h q.le,
    mul_nonneg q.le (mul_nonneg (exp_pos (-a)).le w.pos.le)]

end Density
end EquivariantThinning.Tori.Late.Cycle
