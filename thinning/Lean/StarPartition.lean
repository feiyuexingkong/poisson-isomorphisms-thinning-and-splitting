module

public import StarOptimal
public import StarWeights

@[expose] public section

/-!
# Partition is equivalent to the full pair criterion for all positive masses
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

theorem partition_iff (b : 0 < T.b) : F.FullTest ↔ T.Partition := by
  constructor
  · rintro ⟨h,e,p⟩
    exact ⟨_,T.toHub_sub h,(T.orientation_iff e b).mp p⟩
  · rintro ⟨B,k,a⟩
    refine ⟨_,T.endpoint B,(T.orientation_iff (T.endpoint B) b).mpr ?_⟩
    rwa [T.toHub_orient k]

lemma Partition.size {T : F.Star} (d : T.Partition) : T.b ≤ 2*(1-2*T.a) := by
  obtain ⟨B,_,u,v⟩ := d
  have q : T.L ≤ 1 - 2*T.a := min_le_right _ _
  linarith only [u,v,q]

lemma Partition.small {T : F.Star} (d : T.Partition) (b : 0 < T.b) :
    ∃ h, F.Endpoint h ∧ F.MatchingCut h ∧ F.weight (T.toHub h) ≤ T.b/2 := by
  obtain ⟨h,a,k⟩ := (T.partition_iff b).mpr d
  rcases le_total (F.weight (T.toHub h)) (T.b/2) with p|p
  · exact ⟨h,a,k,p⟩
  · refine ⟨_,a.reverse_endpoint,a.reverse_cut k,?_⟩
    rw [T.reverse_toHub a,F.weight_drop (T.toHub_sub _)]
    change T.b - _ ≤ T.b / 2
    linarith only [p]

end Star

end Family
end Tori
end EquivariantThinning
