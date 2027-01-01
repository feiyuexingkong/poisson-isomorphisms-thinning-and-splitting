module

public import HeavyEdges

@[expose] public section

/-!
# Retaining every rigid decision at the upper rates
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

lemma forced_with_none (h : I → I → I) {C : Finset (Option I)} (n : none ∈ C) :
    forced (Label.squareWeights F.w) (F.Allowed fun i j => some (h i j)) C =
      F.trapped h (live C) := by
  refine Finset.sum_congr rfl fun ⟨i,j⟩ _ => ?_
  by_cases e : F.edge i j <;> simp [inside,Allowed,e,incident,or_imp,forall_and,n]

variable {F} {h : I → I → I} {t : ℝ}

lemma Endpoint.forced_without_none (a : F.Endpoint h)
    {C : Finset (Option I)} (n : none ∉ C) :
    forced (Label.squareWeights F.w) (F.Allowed fun i j => some (h i j)) C =
      F.charge (fun i j => h i j = i) (live C) := by
  rw [F.charge_expand,forced,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases e : F.edge i j
  · have z := F.edge_ne e
    rcases (a i j e).1 with b|b <;>
      simp [Allowed,chargeTerm,e,F.symm e,← (a i j e).2,b,z,z.symm,Label.squareWeights,mul_comm]
  · simp [Allowed,incident,or_imp,forall_and,n,chargeTerm,e,mt F.symm e]

theorem Matching.high_scale [StandardBorelSpace S] (m : F.Matching) (a : F.FullTest)
    (lo : 1 - F.beta ≤ t) (hi : t ≤ 1) : ExactPair F.law F.G t := by
  have b : 0 ≤ t := by linarith only [m.beta_le a,lo]
  obtain ⟨h,r,c,l⟩ := m.light_losers a
  rw [F.exact_iff_zero b hi,F.profile_zero_iff b hi]
  refine ⟨_,r.good,fun C => ?_⟩
  rw [F.sum_demand]
  by_cases n : none ∈ C
  · rw [ite_eq_left n,F.forced_with_none h n,r.trapped_eq]
    refine (c _).trans ?_
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (F.weight_le (live C)))]
  · rw [ite_eq_right n,r.forced_without_none n,zero_add]
    exact m.charge_le (fun i j e q => (l i j e q).trans lo) b _

end Family
end Tori
end EquivariantThinning
