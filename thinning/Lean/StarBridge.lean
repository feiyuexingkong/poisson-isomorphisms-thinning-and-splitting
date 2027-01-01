module

public import StarTriple

@[expose] public section

/-!
# The five equivalent tests for a star of rigid pairs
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

theorem bridge [StandardBorelSpace S] (a : F.Arcs) (b : 0 < T.b) (c : 1/3 ≤ T.c) :
    (Universal F.law F.G ↔ F.AllCounts) ∧
    (F.AllCounts ↔ ExactPair F.law F.G 1) ∧
    (ExactPair F.law F.G 1 ↔ F.FullTest) ∧
    (F.FullTest ↔ T.Partition) := by
  obtain ⟨p,q⟩ := a.finite_test (T.triple_rule b c)
  have s := T.partition_iff b
  have r : F.AllPairs ↔ ExactPair F.law F.G 1 := by
    refine ⟨fun h => (F.exact_iff_zero zero_le_one le_rfl).mpr (h _ zero_le_one le_rfl),?_⟩
    exact fun h => T.all_pairs c b (s.mp (F.full_test_iff.mp h))
  exact ⟨p.trans q.symm,q.trans r,F.full_test_iff,s⟩

theorem universal_partition [StandardBorelSpace S] (a : F.Arcs) (b : 0 < T.b) (c : 1/3 ≤ T.c) :
    Universal F.law F.G ↔ T.Partition := by
  obtain ⟨p,q,r,s⟩ := T.bridge a b c
  exact p.trans (q.trans (r.trans s))

end Star

end Family
end Tori
end EquivariantThinning
