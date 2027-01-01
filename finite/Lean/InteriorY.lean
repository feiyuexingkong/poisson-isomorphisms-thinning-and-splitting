module

public import InteriorZ

@[expose] public section

/-! # The second column and the nonnegative endpoint in each lower row -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b e : ℝ} {K R M i : ℕ}

namespace Ready
variable (h : Ready a b K R M)
include h

lemma lag_bound (he : |e| ≤ 8/1000) (hi : i+2 ≤ K) :
    0 ≤ lag (lowerZ a b K R M e) i ∧
    lag (lowerZ a b K R M e) i ≤ 221/1000 * mass a i := by
  obtain ⟨l,u⟩ := h.third_lag he hi
  have p := mass_nonneg h.pa.le i
  have r : 0 ≤ (i:ℝ)/a := div_nonneg (Nat.cast_nonneg _) h.pa.le
  refine ⟨(mul_nonneg (mul_nonneg (by norm_num) r) p).trans l,u.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith [h.t_le (i := i) (by omega)]) p

lemma interior_Y (he : |e| ≤ 8/1000) (hi : i+2 < K) :
    3/100 * mass a i ≤ lowerY a b K R M e i := by
  have e1 := (lowerY_split (a := a) (b := b) (R := R) (M := M) e (show i < K by omega))
  rw [control,ite_eq_left hi] at e1
  have d : 251/1000 ≤ provisional a b K R M i + e := by
    linarith [(h.provisional_box (i := i) (by omega)).1,(abs_le.mp he).1]
  linarith [mul_le_mul_of_nonneg_right d (mass_nonneg h.pa.le i),(h.lag_bound he hi.le).2]

lemma interior_end (he : |e| ≤ 8/1000) (hi : i+2 < K) :
    0 ≤ lowerEnd a b K R M e i := by
  have p := mass_nonneg h.pa.le i
  have e1 := lowerY_split (a := a) (b := b) (R := R) (M := M) e (show i < K by omega)
  rw [control,ite_eq_left hi] at e1
  have d : provisional a b K R M i + e ≤ 724/1000 := by
    linarith [(h.provisional_box (i := i) (by omega)).2,(abs_le.mp he).2]
  have f := mul_le_mul_of_nonneg_right d p
  have g := (h.third_bounds he hi).2
  rw [lowerEnd,ite_eq_left (show i < K by omega)]
  rcases le_total (i:ℝ) (997/1000*a) with u|u
  · rw [h.line_small u]
    linarith [(h.lag_bound he hi.le).1]
  have w := (le_div_iff₀ h.pa).mpr u
  linarith [(h.third_lag he hi.le).1,mul_le_mul_of_nonneg_right w p,
    mul_le_mul_of_nonneg_right (h.line_bound i) p]

end Ready

end Closing
end FinitePoissonSplitting
