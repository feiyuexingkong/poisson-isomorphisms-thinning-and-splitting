module

public import SaturatedMatching
public import TorusPair

@[expose] public section

/-!
# Five labels with two rigid edges
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Five
open TV Coordinates

def J (i : Fin 5) : Finset (Fin 4) :=
  if i = 0 then {0,1} else if i = 1 then {2,3}
  else if i = 2 then {0,2} else if i = 3 then {1,3} else Finset.univ

def w (i : Fin 5) : ℝ :=
  (if i = 0 then 1 else if i = 1 then 2 else if i = 4 then 1 else 4) / 12

lemma nonempty : ∀ i, (J i).Nonempty := by decide

lemma pos (i) : 0 < w i := by unfold w; split_ifs <;> norm_num
lemma total : ∑ i, w i = 1 := by norm_num [Fin.sum_univ_succ,w]

def model := family J nonempty w pos total

lemma edge_list : ∀ i j, model.edge i j ↔
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
  change ∀ i j, edge J i j ↔ _
  simp only [edge_iff_disjoint]
  decide

lemma matching : model.Matching := by
  intro i j k a b
  rw [edge_list] at a b
  grind

lemma outside (i j) (a : model.edge i j) :
    max (model.w i) (model.w j) ≤ 1 - model.w i - model.w j := by
  rw [edge_list] at a
  change max (w i) (w j) ≤ 1 - w i - w j
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [w,max_def]

lemma beta : model.beta = 1/4 := by
  have e : model.w = w := rfl
  norm_num [Family.beta,Family.edgeTerm,e,edge_list,Fin.sum_univ_succ,w]

lemma fails : ¬ model.FullTest :=
  matching.saturated beta 4 (by intro i; norm_num [edge_list])

theorem obstruction : ¬ ExactPair model.law (action J) 1 ∧ ¬ Universal model.law (action J) := by
  have p : ¬ ExactPair model.law model.G 1 := mt model.full_test_iff.mp fails
  exact ⟨p,fun h => p ((model.exact_iff_zero zero_le_one le_rfl).mpr
    (universal_pair_test h zero_le_one le_rfl))⟩

end Tori.Five
end EquivariantThinning
