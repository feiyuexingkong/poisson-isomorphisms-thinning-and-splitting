module

public import TorusSufficient
public import TripleMatching

@[expose] public section

/-!
# The matching bridge and the finite triple test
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

open TV

variable [StandardBorelSpace S] {F}

theorem Arcs.matching_counts (a : F.Arcs) (m : F.Matching) (b : F.FullTest) :
    F.AllCounts := by
  have r := m.triple_rule b
  exact a.all_counts r (fun t lo hi => (F.scale m b t lo hi).profile)

theorem Arcs.bridge (a : F.Arcs) (m : F.Matching) :
    (Universal F.law F.G ↔ F.AllCounts) ∧
    (F.AllCounts ↔ ExactPair F.law F.G 1) ∧
    (ExactPair F.law F.G 1 ↔ F.FullTest) := by
  have x : Universal F.law F.G → ExactPair F.law F.G 1 :=
    fun p => (F.exact_iff_zero zero_le_one le_rfl).mpr (universal_pair_test p zero_le_one le_rfl)
  have y : F.AllCounts → Universal F.law F.G := universal_of_all_counts
  have z : ExactPair F.law F.G 1 → F.AllCounts := a.matching_counts m ∘ F.full_test_iff.mp
  exact ⟨⟨z ∘ x,y⟩,⟨x ∘ y,z⟩,F.full_test_iff⟩

end Family

namespace Coordinates
open TV

variable {I D : Type*} [Fintype I] [Fintype D]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable (J : I → Finset D) (nonempty : ∀ i, (J i).Nonempty)
variable (w : I → ℝ) (pos : ∀ i, 0 < w i) (total : ∑ i, w i = 1)

/-- Corollary 6.8, including the finite transportation problem for triples. -/
theorem finite_test :
    let F := family J nonempty w pos total
    (F.TripleRule ↔ ∃ M, F.TripleTable M) ∧
    (F.TripleRule → (Universal F.law F.G ↔ F.AllPairs) ∧ (F.AllCounts ↔ F.AllPairs)) ∧
    (∃ C : Set (Set ℝ), C.Finite ∧ (∀ B ∈ C, ∃ a b, B = Icc a b) ∧
      {t ∈ Icc (0:ℝ) 1 | pairBest F.law F.G t = 0} = ⋃₀ C) := by
  intro F
  exact ⟨F.triple_table_iff,(arcs J nonempty w pos total).finite_test,F.profile_intervals⟩

end Coordinates
end Tori
end EquivariantThinning
