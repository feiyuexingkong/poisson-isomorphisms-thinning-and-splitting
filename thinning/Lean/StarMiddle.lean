module

public import StarLow
public import StarHigh

@[expose] public section

/-!
# Intermediate rates by directing every edge to the centre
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

lemma choose_hub : F.Endpoint (fun _ _ => T.hub) :=
  fun i j e => ⟨(T.cover i j e).imp Eq.symm Eq.symm,rfl⟩

lemma all_hub : T.toHub (fun _ _ => T.hub) = T.leaves := by simp [toHub]

lemma middle_scale [StandardBorelSpace S] (c : 1/3 ≤ T.c) (r : T.Partition) {t : ℝ}
    (lo : 2/3 ≤ t) (u : t ≤ 2*T.a) (hi : t ≤ 1) : ExactPair F.law F.G t := by
  have n : 0 ≤ t := by linarith only [lo]
  refine T.choose_hub.scale n hi ?_ ?_
  · intro i
    by_cases p : i = T.hub
    · subst i
      rw [T.assigned_hub,T.all_hub]
      change 2 * T.b ≤ t
      linarith only [T.total_le c,u,lo]
    · rw [T.assigned_leaf _ p]
      simpa [Ne.symm p] using n
  · intro B
    by_cases p : T.hub ∈ B
    · rw [T.cross_at p,T.all_hub,← mul_assoc]
      exact T.middle_scalar (F.member_weight p) (F.weight_nonneg _) (T.diff_left B) (T.diff_out B)
        u (by linarith only [r.size,u])
    · have k : F.cross (fun _ _ => T.hub) B = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ite_eq_right fun h => ?_
        have z : T.hub = i := h.2.2.2
        exact p (z.symm ▸ h.1)
      rw [k]
      nlinarith only [mul_nonneg (F.weight_nonneg B) (sub_nonneg.mpr (F.weight_le B)),
        mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (F.weight_le B))]

end Star

end Family
end Tori
end EquivariantThinning
