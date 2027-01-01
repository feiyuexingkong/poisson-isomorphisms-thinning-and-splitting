module

public import ExpandRecord
public import ForestCounts

@[expose] public section

/-! # Appending independent records preserves the entire forest law -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config Forest

variable {I E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
  {r : ℝ≥0} {μ : Measure (Config E)} {A : I → Set E}
  {F : I → Config E × ℝ → ℝ} {level : I → ℕ}

def continued (A : I → Set E) (F : I → Config E × ℝ → ℝ) (i : I) :=
  expanded (count (A i)) (F i)

theorem Forest.continue_at (a : Forest μ A level F) (P : Poisson η r μ)
    (rel : ∀ i j, j ≠ i → level i ≤ level j → Compatible (A i) (A j)) :
    Forest μ A level (continued A F) := by
  have := P.prob
  have g := fun i => expanded_fresh (P.mcount _ (a.sets i) (a.bdd i)) (a.meas i) (a.fresh i)
  refine ⟨a.sets,a.bdd,fun i => (g i).measurable.snd,?_,fun i => (g i).map_eq,?_⟩
  · intro i x y c u
    unfold continued expanded twain
    simp only [comp_apply,count_eq_of_cut c,a.inside i x y c]
  · intro i j ne le u x y hn he
    have h := compatible_blind (a.bdd j) (rel i j ne le) x y hn he
    have l : ∀ v, F j (x,v) = F j (y,v) := fun v => a.order i j ne le v x y hn he
    unfold continued expanded twain
    simp only [comp_apply,h,l]

theorem Forest.continued_word [Countable I] (a : Forest μ A level F) (P : Poisson η r μ) :
    ∀ᵐ z ∂μ.prod (seeds I), ∀ i, word (allRecords (continued A F) z i) =
      append (count (A i) z.1) (word (F i (z.1,(pairCode.sample () (z.2 i)).1)),
        word (pairCode.sample () (z.2 i)).2) := by
  have := P.prob
  exact nodewise (p := fun i z => word (continued A F i z) =
    append (count (A i) z.1) (word (F i (z.1,(pairCode.sample () z.2).1)),
      word (pairCode.sample () z.2).2))
    (fun i => expanded_word (P.mcount _ (a.sets i) (a.bdd i)) (a.meas i) (a.fresh i))

end UniversalPoisson.Tree
