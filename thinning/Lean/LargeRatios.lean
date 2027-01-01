module

public import DistinctRows
public import SoloSupport

@[expose] public section

/-!
# Uniform capacity bounds for all large output counts
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Large
open TV Counts CircleRows Bands Rounding

variable {I : Type*} [Fintype I] {a b : ℝ} {m n r j k d t : ℕ}

open Real

structure Window (m : ℕ) (a b : ℝ) : Prop where
  width : 48 ≤ m
  pos : 0 < a
  small : a ≤ 1/16
  lo : 0 ≤ b
  hi : b ≤ U a

lemma orbit_succ (m : ℕ) (a : ℝ) (n : ℕ) :
    orbit m a (n+1) = orbit m a n * (a / m) := by
  rw [orbit,orbit,pow_succ,mul_assoc]

lemma orbit_pair_step (h : 2 ≤ m) (a : ℝ) (n : ℕ) :
    (m:ℝ)^2 * orbit m a (n+2) = exp (-a) * a^2 * (a / m)^n := by
  have p := Bands.card_pos h
  rw [orbit,pow_add,div_pow a (m:ℝ) 2]
  field_simp

namespace Window
variable (w : Window m a b)
include w

lemma card : 2 ≤ m := le_trans (by decide) w.width

lemma real_card : 0 < (m:ℝ) := Bands.card_pos w.card

lemma unit : a ≤ 1 := w.small.trans (by norm_num)

lemma bound : b ≤ a^2 / 2 := w.hi.trans (U_upper w.pos.le)

lemma half : 2*b ≤ a := by nlinarith only [w.bound,w.unit,w.pos]

lemma square : 15 * orbit m b 2 ≤ 4 * (m:ℝ)^2 * orbit m a 4 := by
  have x : 15 * exp (-b) * b^2 ≤ 4 * exp (-a) * a^4 := by
    have f : 15/16 ≤ exp (-a) := by linarith only [w.small,add_one_le_exp (-a)]
    linarith only [mul_le_mul_of_nonneg_right f (show 0 ≤ a^4 by positivity),
      mul_le_of_le_one_left (sq_nonneg b) (exp_le_one_iff.mpr (neg_nonpos.mpr w.lo)),
      pow_le_pow_left₀ w.lo w.bound 2]
  rw [mul_assoc 4,orbit_pair_step w.card a 2,orbit]
  convert div_le_div_of_nonneg_right x (sq_nonneg (m:ℝ)) using 1 <;> ring

lemma cube : 80 * orbit m b 3 ≤ (m:ℝ)^2 * orbit m a 5 := by
  have x : 80 * exp (-b) * b^3 ≤ exp (-a) * a^5 := by
    have f : 15/16 ≤ exp (-a) := by linarith only [w.small,add_one_le_exp (-a)]
    have p := w.pos
    linarith only [mul_le_mul_of_nonneg_right f (show 0 ≤ a^5 by positivity),
      mul_le_of_le_one_left (show 0 ≤ b^3 from pow_nonneg w.lo _) (exp_le_one_iff.mpr (neg_nonpos.mpr w.lo)),
      pow_le_pow_left₀ w.lo w.bound 3,
      mul_le_mul_of_nonneg_right w.small (show 0 ≤ a^5 by positivity),show 0 ≤ a^5 by positivity]
  rw [orbit_pair_step w.card a 3,orbit]
  convert div_le_div_of_nonneg_right x (show 0 ≤ (m:ℝ)^3 by positivity) using 1 <;> ring

lemma higher (h : 3 ≤ n) :
    4 * (n+1:ℝ) * (n+2) * orbit m b n ≤ (m:ℝ)^2 * orbit m a (n+2) := by
  induction n, h using Nat.le_induction with
  | base => norm_num; exact w.cube
  | succ n _ ih =>
    have f := w.real_card
    have q : (n+3:ℝ) * b ≤ (n+1:ℝ) * a := by
      have x : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by assumption)
      nlinarith only [w.half,w.lo,mul_le_mul_of_nonneg_left w.half (Nat.cast_nonneg (α := ℝ) n),x,
        mul_le_mul_of_nonneg_right x w.lo]
    have l : 0 ≤ orbit m b n := by have := w.lo; unfold orbit; positivity
    rw [Nat.cast_succ,orbit_succ m b,show n+1+2 = n+2+1 by omega,orbit_succ m a (n+2)]
    apply le_trans _ (show 4 * (n+1:ℝ) * (n+2) * orbit m b n * (a/m) ≤ _ by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ih (div_nonneg w.pos.le f.le))
    convert mul_le_mul_of_nonneg_left q
      (show 0 ≤ 4 * (n+2:ℝ) * orbit m b n / m by positivity) using 1 <;> ring

end Window

end EquivariantThinning.Tori.Large
