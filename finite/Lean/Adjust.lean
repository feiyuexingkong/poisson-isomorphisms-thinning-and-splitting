module

public import ThirdColumn

@[expose] public section

/-! # Closing the third column without changing the prescribed singleton mass -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


variable {a b : ℝ} {K R M i : ℕ}

namespace Ready
variable (h : Ready a b K R M)
include h

lemma half : 4999/10000 ≤ windowTotal a K ∧ windowTotal a K ≤ 5001/10000 := by
  have u := abs_le.mp (h.center_tail (n := K-2) (by omega) (by omega))
  unfold windowTotal
  constructor <;> linarith [u.1,u.2]

lemma base_bounds : 98/1000 ≤ baseThird a b K R M ∧ baseThird a b K R M ≤ 102/1000 := by
  have w : (∑ i ∈ Finset.range (K-2), mass a i) = windowTotal a K := by
    rw [windowTotal,poissonTail_finite,sub_sub_cancel]
  have l := Finset.sum_le_sum (s := Finset.range (K-2))
    (fun i hi => (h.third_base (i := i) (by have := Finset.mem_range.mp hi; omega)).1)
  have u := Finset.sum_le_sum (s := Finset.range (K-2))
    (fun i hi => (h.third_base (i := i) (by have := Finset.mem_range.mp hi; omega)).2)
  rw [← Finset.mul_sum,w] at l u
  have k := h.Klo
  obtain ⟨p,q⟩ := h.third_penultimate (e := 0) (i := K-2) (by norm_num) (by omega)
  rw [baseThird,Finset.sum_range_succ]
  constructor <;> linarith [h.half.1,h.half.2,mass_nonneg h.pa.le (K-2),
    h.center_small (n := K-2) (by omega)]

lemma adjust_ok : |adjust a b K R M| ≤ 8/1000 := by
  obtain ⟨l,u⟩ := h.base_bounds
  have p : 0 < 2*windowTotal a K := by linarith [h.half.1]
  rw [adjust,abs_le,le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith [h.half.1,h.third.1,h.third.2,h.match_nonneg (j := 3) le_rfl,
    h.match_control (j := 3) le_rfl h.Mthree]

lemma third_closed :
    HasSum (fun i => lowerZ a b K R M (adjust a b K R M) i + far a b K R M i 3) (mass b 3) := by
  have p : 0 < 2*windowTotal a K := by linarith [h.half.1]
  have e := (h.third_total (adjust a b K R M)).add (h.far_col (j := 3) le_rfl)
  have z : adjust a b K R M * (2*windowTotal a K) =
      baseThird a b K R M + matchMass a b K R M 3 - mass b 3 := div_mul_cancel₀ _ p.ne'
  rw [z,high,ite_eq_right h.Mthree.not_gt,add_zero] at e
  simpa only [show baseThird a b K R M -
      (baseThird a b K R M + matchMass a b K R M 3 - mass b 3) +
      matchMass a b K R M 3 = mass b 3 by ring] using e

end Ready

end Closing
end FinitePoissonSplitting
