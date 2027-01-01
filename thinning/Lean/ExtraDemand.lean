module

public import LargeRatios

@[expose] public section

/-!
# An integral number of complete input rows and the residual demand
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Large
open TV Counts CircleRows Bands Rounding

variable {I : Type*} [Fintype I] {a b : ℝ} {m n r j k d t : ℕ}

def demand (m : ℕ) (a b : ℝ) (n : ℕ) := ⌊orbit m b n / orbit m a (n+2)⌋₊

lemma pair_count_bound (l : r ≤ n) (h : 2*(n+2) ≤ m) :
    (m:ℝ)^2 * ((r+2).choose 2 : ℝ) ≤
      4 * (n+1:ℝ) * (n+2) * ((m-r).choose 2 : ℝ) := by
  have u : (2:ℝ) * (n+2) ≤ m := by exact_mod_cast h
  have v : (r:ℝ) ≤ n := by exact_mod_cast l
  have p : ((r+2).choose 2 : ℝ) ≤ (n+1:ℝ) * (n+2) / 2 := by
    rw [pairs (by omega : 2 ≤ r+2),Nat.cast_add,Nat.cast_ofNat]
    nlinarith only [v,mul_self_le_mul_self (Nat.cast_nonneg _) v]
  have q : (m:ℝ)^2 ≤ 8 * ((m-r).choose 2 : ℝ) := by
    rw [pairs (by omega : 2 ≤ m-r),Nat.cast_sub (by omega : r ≤ m)]
    nlinarith only [mul_le_mul (show (m:ℝ) ≤ 2*(m-r) by linarith only [u,v])
      (show (m:ℝ) ≤ 2*(m-r-1) by linarith only [u,v]) (Nat.cast_nonneg _)
        (show 0 ≤ 2*((m:ℝ)-r) by linarith only [u,v,Nat.cast_nonneg (α := ℝ) m])]
  exact le_trans (mul_le_mul q p (Nat.cast_nonneg _) (by positivity)) (by apply le_of_eq; ring)

namespace Window
variable (w : Window m a b)
include w

lemma supply (n : ℕ) :
    demand m a b n * orbit m a (n+2) ≤ orbit m b n ∧
    orbit m b n < (demand m a b n + 1 : ℝ) * orbit m a (n+2) := by
  have p := orbit_pos w.card w.pos (n+2)
  have q : 0 ≤ orbit m b n := by have := w.lo; unfold orbit; positivity
  exact ⟨(le_div_iff₀ p).mp (Nat.floor_le (div_nonneg q p.le)),
    (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)⟩

lemma spend_high (h : 3 ≤ n) :
    4 * (n+1:ℝ) * (n+2) * demand m a b n ≤ (m:ℝ)^2 := by
  apply le_of_mul_le_mul_right _ (orbit_pos w.card w.pos (n+2))
  rw [mul_assoc _ (demand _ _ _ _ : ℝ)]
  exact le_trans (mul_le_mul_of_nonneg_left (w.supply n).1 (by positivity)) (w.higher h)

lemma spend_solo (h : 2 ≤ n) :
    15 * (demand m a b n : ℝ) ≤ 4 * (m:ℝ)^2 := by
  rcases h.eq_or_lt with e|r
  · subst n
    apply le_of_mul_le_mul_right _ (orbit_pos w.card w.pos 4)
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (w.supply 2).1 (by norm_num)) w.square
  have t : (3:ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt r)
  have v : 15 ≤ 4 * (4 * (n+1:ℝ) * (n+2)) := by nlinarith
  exact le_trans (mul_le_mul_of_nonneg_right v (Nat.cast_nonneg _)) (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (w.spend_high r) (by norm_num))

lemma spend_many (h : 3 ≤ n) (l : r ≤ n) (k : 2*(n+2) ≤ m) :
    demand m a b n ≤ quota m r := by
  apply (Nat.le_div_iff_mul_le (Nat.choose_pos (by omega : 2 ≤ r+2))).mpr
  have q : (demand m a b n : ℝ) * (r+2).choose 2 ≤ ((m-r).choose 2 : ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * (n+1:ℝ) * (n+2) by positivity)
    rw [← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right (w.spend_high h) (Nat.cast_nonneg _))
      (pair_count_bound l k)
  exact_mod_cast q

end Window

end EquivariantThinning.Tori.Large
