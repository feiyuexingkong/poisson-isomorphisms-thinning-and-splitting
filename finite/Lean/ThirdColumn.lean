module

public import BoundarySlack

@[expose] public section

/-! # Dependence of the third-column total on the scalar adjustment -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Closing


def windowMass (a : ℝ) (K i : ℕ) := if i+2 < K then mass a i else 0
def windowTotal (a : ℝ) (K : ℕ) := 1-poissonTail a (K-2)
def baseThird (a b : ℝ) (K R M : ℕ) :=
  ∑ i ∈ Finset.range (K-2+1), lowerZ a b K R M 0 i

def adjust (a b : ℝ) (K R M : ℕ) :=
  (baseThird a b K R M + matchMass a b K R M 3 - mass b 3) / (2*windowTotal a K)

variable {a b e : ℝ} {K R M i : ℕ}

lemma window_sum (a : ℝ) (K : ℕ) : HasSum (windowMass a K) (windowTotal a K) := by
  have h : HasSum (windowMass a K) (∑ i ∈ Finset.range (K-2),windowMass a K i) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [windowMass,ite_eq_right (by have := mt Finset.mem_range.mpr hi;omega)]
  rw [windowTotal,poissonTail_finite,sub_sub_cancel]
  have w : (∑ i ∈ Finset.range (K-2),windowMass a K i) =
      ∑ i ∈ Finset.range (K-2),mass a i :=
    Finset.sum_congr rfl fun i hi => ite_eq_left (by have := Finset.mem_range.mp hi;omega)
  rwa [w] at h

lemma lag_sum {f : CountSeq} {s : ℝ} (h : HasSum f s) : HasSum (lag f) s := by
  have e : HasSum (fun i => lag f (i+1)) s := h
  simpa only [lag,zero_add] using Completion.startSum e

lemma control_change (a b : ℝ) (K R M : ℕ) (e : ℝ) (i : ℕ) :
    control a b K R M e i = control a b K R M 0 i + e * windowMass a K i := by
  rw [control,control,windowMass]
  split <;> ring

lemma lag_change (a b : ℝ) (K R M : ℕ) (e : ℝ) (i : ℕ) :
    lag (control a b K R M e) i =
      lag (control a b K R M 0) i + e * lag (windowMass a K) i := by
  cases i with
  | zero => simp [lag]
  | succ i => exact control_change a b K R M e i

lemma third_affine (a b : ℝ) (K R M : ℕ) (e : ℝ) (i : ℕ) :
    lowerZ a b K R M e i = lowerZ a b K R M 0 i -
    e * (windowMass a K i + lag (windowMass a K) i) := by
  by_cases hi : i < K
  · rw [Ready.lowerZ_split e hi,Ready.lowerZ_split 0 hi,control_change a b K R M e,
      lag_change a b K R M e]
    ring
  rw [lowerZ_off a b R M e (not_lt.mp hi),lowerZ_off a b R M 0 (not_lt.mp hi),
    windowMass,ite_eq_right (by omega)]
  cases i <;> simp [lag,windowMass]
  omega

namespace Ready
variable (h : Ready a b K R M)
include h

lemma base_sum : HasSum (lowerZ a b K R M 0) (baseThird a b K R M) := by
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  exact h.lowerZ_support 0 (by have := mt Finset.mem_range.mpr hi;omega)

lemma third_total (e : ℝ) : HasSum (lowerZ a b K R M e)
    (baseThird a b K R M - e * (2*windowTotal a K)) := by
  have s := window_sum a K
  have v := h.base_sum.sub ((s.add (lag_sum s)).mul_left e)
  rw [← two_mul] at v
  refine v.congr_fun fun i => ?_
  exact third_affine a b K R M e i

end Ready

end Closing
end FinitePoissonSplitting
