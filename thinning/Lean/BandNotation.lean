module

public import PoissonHit

@[expose] public section

/-!
# Equal circle masses and the interval inequalities
-/
open Real Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Bands
open Counts TV

variable {a b x v : ℝ}

variable {m k : ℕ}

def orbit (m : ℕ) (a : ℝ) (j : ℕ) := exp (-a) * (a/m)^j

def scale (m : ℕ) (a b : ℝ) := pois b 1 / (m * orbit m a 2)

def unassigned (m : ℕ) (a : ℝ) (k : ℕ) :=
  pois a 0 + pois a 1 + ((m.choose 2 : ℝ) - m * k) * orbit m a 2

def inequalities (m : ℕ) (a b : ℝ) (k : ℕ) :=
  (m : ℝ) * k * orbit m a 2 ≤ pois b 1 ∧ unassigned m a k ≤ pois b 0

def test (m : ℕ) (a b : ℝ) :=
  ∃ k : ℕ, 2*k < m ∧ inequalities m a b k

lemma card_pos (hm : 2 ≤ m) : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)

lemma small (hm : 2 ≤ m) (l : a ≤ 1 / m) : a ≤ 1/2 := by
  have t : (2:ℝ) ≤ m := by exact_mod_cast hm
  exact l.trans (one_div_le_one_div_of_le (by norm_num) t)

lemma orbit_pos (hm : 2 ≤ m) (ha : 0 < a) (j : ℕ) : 0 < orbit m a j :=
  mul_pos (exp_pos _) (pow_pos (div_pos ha (card_pos hm)) j)

lemma orbit_two (m : ℕ) (a : ℝ) : orbit m a 2 = 2 * pois a 2 * (1/m)^2 := by
  rw [orbit,pois_two]
  ring

lemma pair_scaled (hm : 2 ≤ m) (a : ℝ) : pois a 2 = (m:ℝ)^2 / 2 * orbit m a 2 := by
  have p := card_pos hm
  rw [orbit_two]
  field_simp

lemma pairs (hm : 2 ≤ m) : (m.choose 2 : ℝ) = (m:ℝ) * (m - 1 : ℝ) / 2 := by
  have t : 2 * (m.choose 2 : ℝ) = (m:ℝ) * ((m - 1 : ℕ):ℝ) := by
    exact_mod_cast Nat.two_mul_choose_two m
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at t
  linarith only [t]

lemma scale_nonneg (hm : 2 ≤ m) (ha : 0 < a) (hb : 0 ≤ b) : 0 ≤ scale m a b :=
  div_nonneg ((pois_law hb).nonneg _) (mul_pos (card_pos hm) (orbit_pos hm ha _)).le

lemma slot_scale (hm : 2 ≤ m) (ha : 0 < a) (b : ℝ) :
    pois b 1 * (1 / m) = orbit m a 2 * scale m a b := by
  have p := card_pos hm
  have q := orbit_pos hm ha 2
  rw [scale]
  field_simp

lemma scale_iff (hm : 2 ≤ m) (ha : 0 < a) :
    k ≤ scale m a b ↔ (m:ℝ) * k * orbit m a 2 ≤ pois b 1 := by
  rw [scale,le_div_iff₀ (mul_pos (card_pos hm) (orbit_pos hm ha _))]
  ring_nf

end Tori.Bands
end EquivariantThinning
