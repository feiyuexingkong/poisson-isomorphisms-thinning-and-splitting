module

public import ExtraDemand

@[expose] public section

/-!
# The designated row suffices at large counts and pays any fractional remainder below them
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Large
open TV Counts CircleRows Bands Rounding

variable {I : Type*} [Fintype I] {a b : ℝ} {m n r j k d t : ℕ}

namespace Window
variable (w : Window m a b)
include w

lemma large_source (h : 3 ≤ n) (e : m < 2*(n+2)) (l : j ≤ n) :
    (j+1:ℝ) * orbit m b n ≤ orbit m a (n+1) := by
  have p := w.real_card
  have t := w.higher h
  rw [orbit_succ m a (n+1),show (m:ℝ)^2 * (orbit m a (n+1) * (a / m)) =
    m * a * orbit m a (n+1) by field_simp] at t
  have v : (m:ℝ) < 2 * (n+2:ℝ) := by exact_mod_cast e
  have q : (j+1:ℝ) ≤ n+1 := by exact_mod_cast Nat.succ_le_succ l
  have k : (m:ℝ) * a ≤ 4 * (n+2:ℝ) := by linarith only [v,p,mul_le_of_le_one_right p.le w.unit]
  have r : 0 ≤ orbit m b n := by have := w.lo; unfold orbit; positivity
  apply le_of_mul_le_mul_left _ (show 0 < 4 * (n+2:ℝ) by positivity)
  rw [← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (show 4 * (n+2:ℝ) * (j+1) ≤ 4 * (n+1) * (n+2) by
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ (n+2:ℝ) by positivity)]) r)
    (t.trans (mul_le_mul_of_nonneg_right k (orbit_pos w.card w.pos _).le))

lemma small_source (e : 2*(n+2) ≤ m) (l : j ≤ n) :
    (j+1:ℝ) * orbit m a (n+2) ≤ orbit m a (n+1) := by
  have q : (j+1:ℝ) ≤ m := by exact_mod_cast (show j+1 ≤ m by omega)
  have l : (j+1:ℝ) * (a / m) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one w.real_card]
    exact (mul_le_of_le_one_right (by positivity) w.unit).trans q
  rw [orbit_succ m a (n+1),mul_left_comm]
  exact mul_le_of_le_one_right (orbit_pos w.card w.pos _).le l

end Window

end EquivariantThinning.Tori.Large
