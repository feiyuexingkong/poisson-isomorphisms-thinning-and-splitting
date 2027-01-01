module

public import LargeRatios

@[expose] public section

/-!
# Counting the triple resources available for mixed pairs and singletons
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Large
open TV Counts CircleRows Bands Rounding

variable {I : Type*} [Fintype I] {a b : ℝ} {m n r j k d t : ℕ}

open Real

def pairBudget (m : ℕ) (a : ℝ) := ⌊m * a * exp a / (2+a)^2⌋₊
def slots (m : ℕ) (a : ℝ) := (m.choose 3 - m.choose 2 * pairBudget m a) / m
def pairsDue (m : ℕ) (a b : ℝ) := ⌊orbit m b 2 / orbit m a 3⌋₊

lemma exp_small (l : a ≤ 1/16) : exp a ≤ 16/15 := by
  have x : 15/16 ≤ exp (-a) := by linarith only [l,Real.add_one_le_exp (-a)]
  have t := mul_le_mul_of_nonneg_left x (exp_pos a).le
  rw [← exp_add,add_neg_cancel,exp_zero] at t
  linarith only [t]

lemma bound_small (m : ℕ) (h : 0 < a) (l : a ≤ 1/16) :
    (pairBudget m a : ℝ) ≤ (m:ℝ) * a := by
  refine (Nat.floor_le (show 0 ≤ m * a * exp a / (2+a)^2 by positivity)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [h,exp_small l,sq_nonneg a]) (by positivity)

lemma enough_pairs (hm : 48 ≤ m) (ha : 0 < a) (h : a ≤ 1/16) :
    m.choose 2 * pairBudget m a ≤ m.choose 3 := by
  have k : 3 * pairBudget m a + 2 ≤ m := by
    have p : (48:ℝ) ≤ m := by exact_mod_cast hm
    have q : 3 * (pairBudget m a : ℝ) + 2 ≤ m := by
      linarith only [p,bound_small m ha h,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]
    exact_mod_cast q
  have t := Nat.choose_succ_right_eq m 2
  change m.choose 3 * 3 = m.choose 2 * (m-2) at t
  have j := Nat.mul_le_mul_left (m.choose 2) (show 3 * pairBudget m a ≤ m-2 by omega)
  nlinarith only [t,j]

namespace Window
variable (w : Window m a b)
include w

lemma pair_needs : pairsDue m a b ≤ pairBudget m a := by
  have ha := w.pos
  have z := w.real_card
  have p := orbit_pos w.card ha 3
  apply Nat.floor_mono
  rw [div_le_div_iff₀ p (by positivity : 0 < (2+a)^2)]
  have u : b*(2+a) ≤ a^2 := by
    linarith only [Bands.sharp_U ha.le,mul_le_mul_of_nonneg_right w.hi
      (show 0 ≤ 2+a by positivity)]
  have v : exp (-b) * (b*(2+a))^2 ≤ (a^2)^2 :=
    le_trans (mul_le_of_le_one_left (sq_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr w.lo)))
      (pow_le_pow_left₀ (mul_nonneg w.lo (by positivity)) u 2)
  rw [orbit,orbit,show (m:ℝ)*a*exp a*(exp (-a)*(a/m)^3) = (a^2)^2 / (m:ℝ)^2 by
    rw [exp_neg]; field_simp]
  convert div_le_div_of_nonneg_right v (sq_nonneg (m:ℝ)) using 1
  ring

lemma requests (h : t ≤ slots m a) :
    m.choose 2 * pairsDue m a b + m*t ≤ m.choose 3 := by
  have q := Nat.mul_le_mul_left (m.choose 2) w.pair_needs
  have p := enough_pairs w.width w.pos w.small
  have k := (Nat.le_div_iff_mul_le (by have := w.width; omega : 0 < m)).mp h
  rw [mul_comm t] at k
  omega

lemma pair_remainder :
    orbit m b 2 - pairsDue m a b * orbit m a 3 ∈ Icc 0 (orbit m a 3) := by
  have p := orbit_pos w.card w.pos 3
  have q : 0 ≤ orbit m b 2 := by have := w.lo; unfold orbit; positivity
  have l := (le_div_iff₀ p).mp (Nat.floor_le (div_nonneg q p.le))
  have u := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one (orbit m b 2 / orbit m a 3))
  rw [add_mul,one_mul] at u
  exact ⟨sub_nonneg.mpr l,sub_le_iff_le_add'.mpr u.le⟩

end Window

end EquivariantThinning.Tori.Large
