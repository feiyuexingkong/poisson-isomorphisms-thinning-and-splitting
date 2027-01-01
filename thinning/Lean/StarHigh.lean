module

public import StarPartition

@[expose] public section

/-!
# A cut test for keeping all rigid decisions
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

def assigned (h : I → I → I) (i : I) :=
  ∑ j, if F.edge i j ∧ h i j = i then F.w j else 0

variable {F} {h : I → I → I} {t : ℝ}

lemma assigned_charge (v : ∀ i, 2 * F.assigned h i ≤ t) (B : Finset I) :
    F.charge (fun i j => h i j = i) B ≤ t * F.weight B := by
  rw [charge,← F.membership,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases e : i ∈ B
  · have b := mul_le_mul_of_nonneg_left (v i) (F.pos i).le
    simp only [chargeTerm,e,true_and,ite_true]
    have u (j) : (if F.edge i j ∧ h i j = i then F.w i * F.w j else 0) =
        F.w i * (if F.edge i j ∧ h i j = i then F.w j else 0) := by rw [mul_ite,mul_zero]
    simp only [u,← Finset.mul_sum]
    unfold assigned at b
    linarith only [b]
  · simp [chargeTerm,e]

lemma Endpoint.scale [StandardBorelSpace S] (a : F.Endpoint h)
    (lo : 0 ≤ t) (hi : t ≤ 1) (v : ∀ i, 2 * F.assigned h i ≤ t)
    (c : ∀ B, F.weight B ^ 2 + 2 * F.cross h B ≤ 1-t + t * F.weight B) :
    ExactPair F.law F.G t := by
  rw [F.exact_iff_zero lo hi,F.profile_zero_iff lo hi]
  refine ⟨_,a.good,fun C => ?_⟩
  rw [F.sum_demand]
  by_cases n : none ∈ C
  · rw [ite_eq_left n,F.forced_with_none h n,a.trapped_eq]
    exact c _
  · rw [ite_eq_right n,a.forced_without_none n,zero_add]
    exact assigned_charge v _

namespace Star

variable (T : F.Star)

lemma assigned_hub (h) : F.assigned h T.hub = F.weight (T.toHub h) := by
  rw [assigned,← F.membership]
  simp [toHub]

lemma assigned_leaf (h) {i} (p : i ≠ T.hub) :
    F.assigned h i = if F.edge i T.hub ∧ h i T.hub = i then T.a else 0 := by
  rw [assigned,Finset.sum_eq_single T.hub]
  · rfl
  · intro j _ e
    exact ite_eq_right fun q => e ((T.cover i j q.1).resolve_left p)
  · simp

lemma high_scale [StandardBorelSpace S] (c : 1/3 ≤ T.c) (b : 0 < T.b) (r : T.Partition)
    (l : 2/3 ≤ t) (s : 2*T.a ≤ t) (u : t ≤ 1) : ExactPair F.law F.G t := by
  obtain ⟨g,a,k,v⟩ := r.small b
  have n : 0 ≤ t := by linarith only [l]
  refine a.scale n u ?_ ?_
  · intro i
    by_cases p : i = T.hub
    · subst i
      rw [T.assigned_hub]
      linarith only [T.total_le c,T.a_pos,l,v]
    · rw [T.assigned_leaf _ p]
      split
      · exact s
      · simpa using n
  · intro B
    refine le_trans (k B) ?_
    nlinarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr (F.weight_le B))]

end Star

end Family
end Tori
end EquivariantThinning
