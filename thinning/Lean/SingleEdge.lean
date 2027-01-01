module

public import SmallEdges

@[expose] public section

/-!
# Exactly one rigid edge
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

def OneEdge (i j : I) :=
  ∀ x y, F.edge x y ↔ (x = i ∧ y = j) ∨ (x = j ∧ y = i)

lemma member_weight {i : I} {B : Finset I} (h : i ∈ B) : F.w i ≤ F.weight B :=
  Finset.single_le_sum (f := F.w) (fun k _ => (F.pos k).le) h

variable {F} {i j : I}

lemma OneEdge.edge (a : F.OneEdge i j) : F.edge i j :=
  (a i j).mpr (Or.inl ⟨rfl,rfl⟩)

lemma OneEdge.matching (a : F.OneEdge i j) : F.Matching := by
  intro x y z p q
  have n := F.edge_ne a.edge
  rw [a] at p q
  grind

lemma OneEdge.cross (a : F.OneEdge i j) (B : Finset I) :
    F.cross (fun _ _ => i) B = if i ∈ B ∧ j ∉ B then F.w i * F.w j else 0 := by
  rw [Family.cross,Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [crossTerm,a.edge]
    · intro y _ ne
      have e : ¬ F.edge i y := fun k => ne (a.matching k a.edge)
      simp [crossTerm,e]
    · simp
  · intro x _ ne
    simp [crossTerm,ne.symm]
  · simp

theorem OneEdge.full_test (a : F.OneEdge i j) :
    F.FullTest ↔ max (F.w i) (F.w j) ≤ 1 - F.w i - F.w j := by
  refine ⟨fun h => h.outside a.edge,fun p => ⟨fun _ _ => i,?_,?_⟩⟩
  · intro x y e
    rw [a] at e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  intro B
  rw [a.cross]
  split
  · rename_i e
    have x := F.member_weight e.1
    have y := F.member_weight (Finset.mem_compl.mpr e.2)
    rw [F.weight_compl] at y
    rcases le_total (F.weight B) (1/2) with h|h
    · have k := (le_max_right _ _).trans p
      have z : 0 ≤ 1 - F.weight B - F.w i := by linarith only [h,x]
      nlinarith only [mul_le_mul_of_nonneg_left k (F.pos i).le,
        mul_nonneg (sub_nonneg.mpr x) z]
    · have k := (le_max_left _ _).trans p
      have z : 0 ≤ F.weight B - F.w j := by linarith only [h,y]
      nlinarith only [mul_le_mul_of_nonneg_left k (F.pos j).le,
        mul_nonneg (sub_nonneg.mpr y) z]
  · nlinarith only [mul_nonneg (F.weight_nonneg B) (sub_nonneg.mpr (F.weight_le B))]

end Family
end Tori
end EquivariantThinning
