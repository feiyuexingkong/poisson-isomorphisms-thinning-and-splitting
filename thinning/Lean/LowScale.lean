module

public import TouchMass

@[expose] public section

/-!
# Deactivating the rigid pairs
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

lemma no_edge_forced (C : Finset (Option I)) :
    forced (Label.squareWeights F.w) (F.Allowed fun _ _ => none) C =
      if none ∈ C then F.weight (live C) ^ 2 + F.touch (live C)ᶜ else 0 := by
  rw [forced,Fintype.sum_prod_type]
  by_cases n : none ∈ C
  · rw [ite_eq_left n,← F.weight_square,touch,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : F.edge i j <;> by_cases l : some i ∈ C <;> by_cases r : some j ∈ C <;>
      simp [Allowed,Label.squareWeights,incident,or_imp,forall_and,touchTerm,e,n,l,r]
  · rw [ite_eq_right n]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ite_eq_right fun h => ?_
    exact n (h none (by simp [Allowed,incident]))

variable {F} {t : ℝ}

lemma Matching.low_cut (m : F.Matching) (a : F.FullTest) (hi : t ≤ 1 - F.beta)
    (B : Finset I) :
    F.weight B ^ 2 + F.touch Bᶜ ≤ 1 - t + t * F.weight B := by
  have x := mul_nonneg (sub_nonneg.mpr (m.touch_le a Bᶜ)) (F.weight_nonneg B)
  have y := mul_nonneg (F.weight_nonneg Bᶜ) (sub_nonneg.mpr (F.touch_le_beta Bᶜ))
  have z := mul_nonneg (sub_nonneg.mpr hi) (F.weight_nonneg Bᶜ)
  rw [F.weight_compl] at x y z
  nlinarith only [x,y,z]

theorem Matching.low_scale [StandardBorelSpace S] (m : F.Matching) (a : F.FullTest)
    (lo : 0 ≤ t) (hi : t ≤ 1 - F.beta) : ExactPair F.law F.G t := by
  have b := hi.trans (sub_le_self _ F.beta_nonneg)
  rw [F.exact_iff_zero lo b,F.profile_zero_iff lo b]
  refine ⟨fun _ _ => none,fun i j _ => ⟨Or.inl rfl,rfl⟩,fun C => ?_⟩
  rw [F.no_edge_forced,F.sum_demand]
  split
  · exact m.low_cut a hi _
  · simp only [zero_add]
    exact mul_nonneg lo (F.weight_nonneg _)

end Family
end Tori
end EquivariantThinning
