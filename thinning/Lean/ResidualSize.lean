module

public import BandNotation
public import ThirdEstimate

@[expose] public section

/-!
# Total mass of higher rows and unused mass after reservations
-/
open Real Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Bands
open Counts TV

variable {a b x v : ℝ}

def residual (a b : ℝ) := tail (pois a) 3 - tail (pois b) 2

def samePairs (m : ℕ) (a : ℝ) := (m:ℝ) * orbit m a 2 / 2

lemma p3 (a : ℝ) : pois a 3 = exp (-a) * a^3 / 6 := by norm_num [pois,Nat.factorial]

lemma exp_lower (h : a ≤ 1/2) : 3/5 ≤ exp (-a) := by
  have p := mul_le_mul_of_nonneg_left (exp_half h) (exp_pos (-a)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at p
  linarith only [p]

lemma tail3_le (ha : 0 ≤ a) : tail (pois a) 3 ≤ a^3/6 := by
  have hp := pois_law ha
  have q := hp.total.mul_left (a^3/6)
  rw [mul_one] at q
  refine hasSum_le ?_ ((hasSum_nat_add_iff' 3).mpr hp.total) q
  intro n
  have z : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have k : 6 ≤ ((n:ℝ)+1) * (n+2) * (n+3) := by
    have e : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    nlinarith [show 0 ≤ (n:ℝ)^3 by positivity]
  rw [pois,pois,pow_add]
  have d : (↑(n+3).factorial : ℝ) = ((n:ℝ)+1) * (n+2) * (n+3) * n.factorial := by
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    ring
  rw [d]
  calc
    _ ≤ exp (-a) * (a^n * a^3) / (6*n.factorial) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right k z.le)
    _ = _ := by ring

lemma residual_nonneg (ha : 0 ≤ a) (h : a ≤ 1/2) (hb : 0 ≤ b) (u : b ≤ U a) :
    0 ≤ residual a b := by
  have p := tail_nonneg (pois_law ha) 4
  have q := tail_two_upper hb
  have w := pow_le_pow_left₀ hb (u.trans (U_upper ha)) 2
  have f := mul_le_mul_of_nonneg_right h (show 0 ≤ a^3 by positivity)
  have g := mul_le_mul_of_nonneg_right (exp_lower h) (show 0 ≤ a^3 by positivity)
  rw [tail,before_succ,p3] at p
  rw [residual,tail]
  linarith only [p,q,w,f,g,show 0 ≤ a^3 by positivity]

variable {m : ℕ}

lemma samePairs_eq (hm : 2 ≤ m) (a : ℝ) : samePairs m a = pois a 2 / m := by
  rw [samePairs,orbit_two]
  have p := card_pos hm
  field_simp

lemma residual_lt (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m) (hb : 0 ≤ b) :
    residual a b < samePairs m a := by
  have q := (le_div_iff₀ (card_pos hm)).mp (show a ≤ 1 / m from l)
  have p := mul_le_mul_of_nonneg_right q (sq_nonneg a)
  have z := mul_le_mul_of_nonneg_right (exp_lower (small hm l)) (sq_nonneg a)
  refine lt_of_le_of_lt (sub_le_self _ (tail_nonneg (pois_law hb) 2))
    ((tail3_le ha.le).trans_lt ?_)
  rw [samePairs_eq hm,pois_two,lt_div_iff₀ (card_pos hm)]
  linarith only [p,z,show 0 < a^2 by positivity]

end Tori.Bands
end EquivariantThinning
