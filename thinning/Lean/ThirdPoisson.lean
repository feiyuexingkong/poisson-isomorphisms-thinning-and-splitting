module

public import SlotRatio

@[expose] public section

/-!
# Bounds for the normalized Poisson tail above two points
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Circles
open Counts TV Bands

variable {m k : ℕ} {a b : ℝ}

open Real Large

def tailRatio (a : ℝ) := tail (pois a) 3 / (exp (-a)*a^3)

lemma third_entry (ha : 0 < a) (n : ℕ) :
    pois a (n+3) ≤ a^3 / 6 * pois a n := by
  have p : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h : 6 * (n.factorial:ℝ) ≤ ((n+3).factorial:ℝ) := by
    have q : 6 * n.factorial ≤ (n+3).factorial := by
      rw [Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ]
      nlinarith only [Nat.zero_le (n*n.factorial),Nat.zero_le (n^2*n.factorial),
        Nat.zero_le (n^3*n.factorial)]
    exact_mod_cast q
  rw [pois,pois,pow_add]
  calc
    _ ≤ exp (-a) * (a^n * a^3) / (6*n.factorial) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h
    _ = _ := by ring

lemma tail_bounds (ha : 0 < a) :
    tailRatio a ∈ Icc (1/6) (exp a/6) := by
  have q := (pois_law ha.le).total
  have s := (hasSum_nat_add_iff' 3).mpr q
  have e : tail (pois a) 3 ≤ a^3/6 := by
    simpa only [tail,before,mul_one] using hasSum_le (third_entry ha) s (q.mul_left (a^3/6))
  unfold tailRatio
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have d : 0 ≤ 1-before (pois a) (3+1) := tail_nonneg (pois_law ha.le) 4
    have g : pois a 3 = exp (-a)*a^3/6 := by norm_num [pois,Nat.factorial]
    rw [before_succ,g] at d
    unfold tail
    linarith only [d]
  · rw [div_le_iff₀ (by positivity)]
    convert e using 1
    rw [exp_neg]
    field_simp

lemma Regime.outer_formula (r : Regime m a) :
    outerWidth m a = 1/2 + m*a*tailRatio a := by
  have p := card_pos r.card
  have q := r.pos
  rw [outerWidth,tailRatio,orbit]
  field_simp

end Tori.Circles
end EquivariantThinning
