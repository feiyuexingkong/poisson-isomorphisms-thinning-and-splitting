module

public import CircleBounds

@[expose] public section

/-!
# Hitting one label in the Poisson rows above size two
-/
open Real Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Bands
open Counts TV

variable {a b x v : ℝ}

/-- Hitting probability on counts at least three, for label probability v. -/
def hit (a v : ℝ) :=
  1 - exp (-(a*v)) - pois a 1 * v - pois a 2 * (2*v-v^2)

lemma avoids (ha : 0 ≤ a) (hv : v ≤ 1) :
    HasSum (fun n => pois a n * (1-v)^n) (exp (-(a*v))) := by
  have p := (pois_law (mul_nonneg ha (sub_nonneg.mpr hv))).total.mul_left (exp (-(a*v)))
  rw [mul_one] at p
  refine p.congr_fun fun n => ?_
  rw [pois,pois,mul_pow,← mul_div_assoc,← mul_assoc,← mul_assoc,← exp_add,
    show -(a*v) + -(a*(1-v)) = -a by ring]
  ring

lemma hit_sum (ha : 0 ≤ a) (hv : v ≤ 1) :
    HasSum (fun n => pois a (n+3) * (1 - (1-v)^(n+3))) (hit a v) := by
  have p := (hasSum_nat_add_iff' 3).mpr ((pois_law ha).total.sub (avoids ha hv))
  have h : HasSum (fun n => pois a (n+3) * (1 - (1-v)^(n+3)))
      (1 - exp (-(a*v)) - before (fun n => pois a n - pois a n * (1-v)^n) 3) := by
    simpa only [before,mul_sub,mul_one] using p
  convert h using 1
  simp only [hit,before_succ,before_zero]
  ring

lemma hit_bound (ha : 0 < a) (h : a < 1) (l : a ≤ v) :
    hit a v < pois a 2 * v^2 := by
  have b : a^2 ≤ a*v := by simpa only [sq] using mul_le_mul_of_nonneg_left l ha.le
  simp only [hit,pois_one,pois_two]
  linarith only [hit_strict ha h b]

end Tori.Bands
end EquivariantThinning
