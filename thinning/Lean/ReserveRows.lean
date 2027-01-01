module

public import RepeatedLabel
public import MixedDegrees
public import ProductMixture

@[expose] public section

/-!
# Every target row of size at least two has a strictly larger designated source
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

open Rounding Bands TV

lemma row_formula (w : F.EqualWeights) (a : ℝ) (z : I → ℕ) :
    F.rowProb a z = Real.exp (-a) * (a * (1 / Fintype.card I))^(∑ i, z i) / denominator z := by
  simp only [rowProb,pois,Finset.prod_div_distrib,Finset.prod_mul_distrib,← Real.exp_sum,
    Finset.sum_neg_distrib,← Finset.mul_sum,F.total,mul_one]
  unfold EqualWeights at w
  simp only [w,Finset.prod_pow_eq_pow_sum,denominator]

variable {F} {a b : ℝ}

theorem reserve_row (w : F.EqualWeights) (hm : 2 ≤ Fintype.card I)
    (ha : 0 < a) (l : a ≤ 1 / Fintype.card I) (hb : 0 ≤ b) (u : b ≤ U a)
    (y : Many I) :
    F.rowProb b y.val < F.rowProb a (reserved y) := by
  have i : y.val (chooseLabel y) ≤ ∑ j, y.val j :=
    Finset.single_le_sum (f := y.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have e := reserve ha (small hm l) hb u l _ y.property i
  rw [F.row_formula w,F.row_formula w,sum_reserved,denominator_reserved,
    div_lt_div_iff₀ (denominator_pos _) (mul_pos (by positivity) (denominator_pos _)),
    ← mul_assoc]
  exact mul_lt_mul_of_pos_right e (denominator_pos _)

theorem reserve_fraction (w : F.EqualWeights) (hm : 2 ≤ Fintype.card I)
    (ha : 0 < a) (l : a ≤ 1 / Fintype.card I) (hb : 0 ≤ b) (u : b ≤ U a)
    (y : Many I) :
    ∃ r ∈ Ico (0:ℝ) 1, F.rowProb a (reserved y) * r = F.rowProb b y.val := by
  have q := F.row_nonneg hb y.val
  have k := reserve_row w hm ha l hb u y
  have p := q.trans_lt k
  exact ⟨_,⟨div_nonneg q p.le,(div_lt_one p).mpr k⟩,mul_div_cancel₀ _ p.ne'⟩

end Family
end Tori
end EquivariantThinning
