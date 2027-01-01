module

public import StarPrice

@[expose] public section

/-!
# Fixed-mass star errors as a function of the partition discrepancy
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Flow TV

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

namespace Star

variable {F} (T : F.Star)

lemma fixed_M (a : T.a = 4/9) {x : ℝ} (h : x ≤ 2/9) :
    T.M x = max 0 (x * (x - 1/9)) := by
  rw [M,a,← max_assoc,max_eq_left (show 2*(4/9)*x - 4/9*(1-4/9) ≤ 0 by linarith only [h])]
  congr 1
  ring

lemma fixed_upper (a : T.a = 4/9) (b : T.b = 2/9) {x : ℝ} (l : 1/9 ≤ x) (h : x ≤ 2/9) :
    T.priceAt x = x * (x - 1/9) := by
  have p : 0 ≤ x * (x - 1/9) := mul_nonneg (by linarith only [l]) (sub_nonneg.mpr l)
  have q : (2/9 - x) * ((2/9 - x) - 1/9) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (by linarith only [l])
  rw [priceAt,b,T.fixed_M a h,T.fixed_M a (by linarith only [l]),max_eq_right p,max_eq_left q,
    max_eq_left p]

lemma fixed_price (a : T.a = 4/9) (b : T.b = 2/9) {x : ℝ} (l : 0 ≤ x) (h : x ≤ T.b) :
    T.priceAt x = |x - 1/9| * (1/9 + |x - 1/9|) := by
  rcases le_total x (1/9) with p|p
  · have k := T.fixed_upper a b (x := T.b-x) (by linarith only [b,p]) (by linarith only [b,l])
    rw [priceAt,sub_sub_cancel,max_comm] at k
    rw [priceAt,k,b,abs_of_nonpos (sub_nonpos.mpr p)]
    ring
  · rw [T.fixed_upper a b p (h.trans_eq b),abs_of_nonneg (sub_nonneg.mpr p)]
    ring

end Star

end Family
end Tori
end EquivariantThinning
