module

public import StarTouch

@[expose] public section

/-!
# All rates up to two thirds using only divisible rows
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

lemma middle_scalar {x z t : ℝ} (h : T.a ≤ x) (l : 0 ≤ z) (b : z ≤ T.b)
    (o : z ≤ 1-x) (u : t ≤ 2*T.a) (q : t + 2*T.a + T.b ≤ 2) :
    x ^ 2 + 2*T.a*z ≤ 1-t+t*x := by
  have v : 0 ≤ 1 + x - z - t := by linarith only [h,o,u]
  have w : 0 ≤ 2 - t - z - 2*T.a := by linarith only [q,b]
  nlinarith only [mul_nonneg (sub_nonneg.mpr o) v,mul_nonneg l w]

lemma low_hub (c : 1/3 ≤ T.c) {B : Finset I} (h : T.hub ∈ B) :
    F.weight B ^ 2 + F.touch Bᶜ ≤ 1-2/3+(2/3)*F.weight B := by
  rw [T.touch_other h]
  have u : T.a ≤ F.weight B := F.member_weight h
  have v := T.diff_out B
  rcases le_total (2/3) (2*T.a) with p|p
  · exact T.middle_scalar u (F.weight_nonneg _) (T.diff_left B) v p
      (by linarith only [T.total_le c,T.b_nonneg])
  · have z := mul_le_mul_of_nonneg_left v (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) T.a_pos.le)
    have k : 2*T.a ≤ 1+F.weight B - 2/3 := by linarith only [u,p]
    nlinarith only [z,mul_le_mul_of_nonneg_right k (sub_nonneg.mpr (F.weight_le B))]

lemma low_leaf (c : 1/3 ≤ T.c) {B : Finset I} (h : T.hub ∉ B) :
    F.weight B ^ 2 + F.touch Bᶜ ≤ 1-2/3+(2/3)*F.weight B := by
  rw [T.touch_hub h]
  have u : T.a ≤ F.weight Bᶜ := F.member_weight (Finset.mem_compl.mpr h)
  rw [F.weight_compl] at u
  rcases le_total (F.weight B) (1/3) with p|p
  · have b : 2*T.a*T.b ≤ 1/3 := by
      nlinarith only [sq_nonneg (T.a - T.b),mul_self_le_mul_self
        (add_nonneg T.a_pos.le T.b_nonneg) (T.total_le c)]
    nlinarith only [b,mul_nonneg (F.weight_nonneg B) (sub_nonneg.mpr p),F.weight_nonneg B]
  · have d : 2*T.b ≤ 4/3 - T.a := by linarith only [T.total_le c,T.a_pos]
    have k : 0 ≤ 1 - T.a + F.weight B - 2/3 := by linarith only [u,p]
    have q : 0 ≤ 1 - T.a - F.weight B := by linarith only [u]
    nlinarith only [mul_le_mul_of_nonneg_left d T.a_pos.le,mul_nonneg q k]

lemma low_scale [StandardBorelSpace S] (c : 1/3 ≤ T.c) {t : ℝ}
    (lo : 0 ≤ t) (hi : t ≤ 2/3) : ExactPair F.law F.G t := by
  have s : t ≤ 1 := by linarith
  rw [F.exact_iff_zero lo s,F.profile_zero_iff lo s]
  refine ⟨fun _ _ => none,fun _ _ _ => ⟨Or.inl rfl,rfl⟩,fun C => ?_⟩
  rw [F.no_edge_forced,F.sum_demand]
  split
  · refine le_trans (b := 1 - 2/3 + 2/3 * F.weight (live C)) ?_ ?_
    · by_cases b : T.hub ∈ live C
      · exact T.low_hub c b
      · exact T.low_leaf c b
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (F.weight_le (live C)))]
  · rw [zero_add]
    exact mul_nonneg lo (F.weight_nonneg _)

end Star

end Family
end Tori
end EquivariantThinning
