module

public import PeriodSlope

@[expose] public section

/-! # Counting actual connected components by point labels -/
open MeasureTheory Set Filter Function Real
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Oscillation


/-- The maximal connected subsets containing points of the admissible set. -/
def components (s : Set ℝ) : Set (Set ℝ) := connectedComponentIn s '' s
def count (s : Set ℝ) : ℕ := (components s).ncard

variable {s : Set ℝ} {x y z : ℝ} {n : ℕ}

lemma same_component (h : Icc x y ⊆ s) (e : x ≤ y) :
    connectedComponentIn s x = connectedComponentIn s y :=
  connectedComponentIn_eq ((isPreconnected_Icc.subset_connectedComponentIn
    (left_mem_Icc.mpr e) h) (right_mem_Icc.mpr e))

lemma distinct (hx : x ∈ s) (hy : y ∈ s) (hz : z ∉ s) (l : x ≤ z) (u : z ≤ y) :
    connectedComponentIn s x ≠ connectedComponentIn s y := by
  intro eq
  have p := mem_connectedComponentIn hx
  have q := mem_connectedComponentIn hy
  rw [← eq] at q
  exact hz (connectedComponentIn_subset s x
    (isPreconnected_connectedComponentIn.ordConnected.out p q ⟨l,u⟩))

lemma labels (f : ℝ → ℕ) (hn : ∀ x ∈ s, f x < n)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → f x = f y →
      connectedComponentIn s x = connectedComponentIn s y) :
    (components s).Finite ∧ count s ≤ n := by
  classical
  let S := fun i => {x | x ∈ s ∧ f x = i}
  let g : ℕ → Set ℝ := fun i => if q : (S i).Nonempty then
    connectedComponentIn s (Classical.choose q) else ∅
  have e : components s ⊆ g '' (↑(Finset.range n) : Set ℕ) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨f x,Finset.mem_range.mpr (hn x hx),?_⟩
    have q : (S (f x)).Nonempty := ⟨x,hx,rfl⟩
    have w : Classical.choose q ∈ s ∧ f (Classical.choose q) = f x := Classical.choose_spec q
    unfold g
    rw [dite_eq_left q]
    rcases le_total (Classical.choose q) x with y|y
    · exact h _ w.1 _ hx y w.2
    exact (h _ hx _ w.1 y w.2.symm).symm
  have v := (Finset.range n).finite_toSet
  have t := v.image g
  refine ⟨t.subset e,(Set.ncard_le_ncard e t).trans ((Set.ncard_image_le v).trans ?_)⟩
  rw [Set.ncard_coe_finset,Finset.card_range]

lemma lower_labels (b : (components s).Finite) (T : Finset ℕ) (f : ℕ → ℝ)
    (yes : ∀ n ∈ T, f n ∈ s)
    (separate : ∀ n ∈ T, ∀ m ∈ T, n < m → ∃ z, f n ≤ z ∧ z ≤ f m ∧ z ∉ s) :
    T.card ≤ count s := by
  classical
  rw [count,Set.ncard_eq_toFinset_card _ b]
  have d : ∀ n ∈ T, ∀ m ∈ T, n < m →
      connectedComponentIn s (f n) ≠ connectedComponentIn s (f m) := by
    intro n hn m hm e
    obtain ⟨z,l,u,hz⟩ := separate n hn m hm e
    exact distinct (yes n hn) (yes m hm) hz l u
  refine Finset.card_le_card_of_injOn (fun n => connectedComponentIn s (f n)) ?_ ?_
  · intro n hn
    exact b.mem_toFinset.mpr ⟨f n,yes n hn,rfl⟩
  intro n hn m hm eq
  exact le_antisymm (le_of_not_gt fun e => d m hm n hn e eq.symm)
    (le_of_not_gt fun e => d n hn m hm e eq)

end Oscillation
end FinitePoissonSplitting
