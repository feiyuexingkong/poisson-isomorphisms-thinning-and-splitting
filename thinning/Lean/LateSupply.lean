module

public import LateLower
public import ThirdEstimate

@[expose] public section

/-!
# Why a single mixed doublet row can supply all missing circle singletons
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

def many (a : ℝ) := tail (pois a) 2

lemma many_nonneg (h : 0 ≤ a) : 0 ≤ many a := tail_nonneg (pois_law h) _

lemma many_eq (ha : 0 ≤ a) : many a = 1 - exp (-U a) := by
  rw [many,tail_two,empty_sum ha]
  ring

namespace Window
variable (w : Window a b)
include w

lemma source_tail : many a ≤ 1/3 := by
  have q : U a ≤ 1/3 := by
    apply le_of_mul_le_mul_right _ (show 0 < a+2 by linarith only [w.pos])
    linarith only [Bands.sharp_U w.pos.le,
      mul_nonneg (show 0 ≤ 1-a from sub_nonneg.mpr w.small)
        (show 0 ≤ 3*a+2 by linarith only [w.pos])]
  rw [many_eq w.pos.le]
  linarith only [q,add_one_le_exp (-U a)]

lemma target_tail : many b ≤ (many a)^2 := by
  have q : 1 - exp (-b) ≤ many a := by
    rw [many_eq w.pos.le]
    exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg w.hi)) _
  have l := exp_le_one_iff.mpr (neg_nonpos.mpr w.lo)
  have t : many b ≤ (1 - exp (-b))^2 := by
    rw [many,tail_two,pois_zero,pois_one]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-b)) (exp_pos (-b)).le]
  exact t.trans (pow_le_pow_left₀ (sub_nonneg.mpr l) q _)

lemma doublets : many a ≤ 3/2 * pois a 2 := by
  have h (n : ℕ) : 3 * pois a (n+3) ≤ pois a (n+2) := by
    rw [pois,pois,Nat.factorial_succ (n+2),Nat.cast_mul,Nat.cast_succ,pow_succ a (n+2),
      ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have d : 3*a ≤ ((n+2:ℕ):ℝ) + 1 := by
      push_cast
      linarith only [w.small,Nat.cast_nonneg (α := ℝ) n]
    have q := w.pos
    linarith only [mul_le_mul_of_nonneg_left d
      (show 0 ≤ exp (-a) * a^(n+2) * (n+2).factorial by positivity)]
  have s3 := (hasSum_nat_add_iff' 3).mpr (pois_law w.pos.le).total
  have s2 := (hasSum_nat_add_iff' 2).mpr (pois_law w.pos.le).total
  have t := hasSum_le h (s3.mul_left 3) s2
  rw [show (3:ℕ) = 2+1 by rfl,Finset.sum_range_succ] at t
  unfold many tail before
  linarith only [t]

end Window

def mixed (a : ℝ) := 2*D.a*D.c*pois a 2

lemma mixed_enough (d : D.a ≤ 1/4) (w : Window a b) : D.a * many a ≤ D.mixed a := by
  have h : 3/2 ≤ 2*D.c := by linarith only [D.center_low d]
  exact le_trans (mul_le_mul_of_nonneg_left (w.doublets.trans
    (mul_le_mul_of_nonneg_right h (pair_pos w.pos).le)) D.lo.le)
    (le_of_eq (by unfold mixed; ring))

def reserveMass (p : ℕ) (b : ℝ) (η : Bool) :=
  many b - if η then D.r p * pois b p else 0

def leftOver (p : ℕ) (a b : ℝ) (η : Bool) :=
  many a - D.r p * pois a p - D.reserveMass p b η

end Density
end EquivariantThinning.Tori.Late.Cycle
