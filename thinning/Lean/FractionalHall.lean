module

public import FiniteFlow
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

/-!
# Rounding exact integer demands with unused supply allowed
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Rounding

variable {I X : Type*} [Fintype I] [Fintype X]

/-- Unit requests have disjoint suppliers whenever a fractional
assignment has the same property. -/
theorem representatives (p : I → X → ℝ) (pos : ∀ i x, 0 ≤ p i x)
    (rows : ∀ i, ∑ x, p i x = 1) (cols : ∀ x, ∑ i, p i x ≤ 1) :
    ∃ f : I → X, Injective f ∧ ∀ i, 0 < p i (f i) := by
  let t := fun i => Finset.univ.filter (fun x => 0 < p i x)
  suffices h : ∀ s : Finset I, s.card ≤ (s.biUnion t).card by
    obtain ⟨f,a,b⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp h
    exact ⟨f,a,fun i => (Finset.mem_filter.mp (b i)).2⟩
  intro s
  let B := s.biUnion t
  have eq (i) (u : i ∈ s) : (∑ x ∈ B, p i x) = 1 := by
    rw [← rows i]
    refine Finset.sum_subset (Finset.subset_univ B) ?_
    intro x _ hx
    exact le_antisymm (le_of_not_gt fun h => hx
      (Finset.mem_biUnion.mpr ⟨i,u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)) (pos _ _)
  have le (x) : (∑ i ∈ s, p i x) ≤ 1 := le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => pos _ _)) (cols x)
  have k := Finset.sum_le_sum (s := B) fun x _ => le x
  rw [Finset.sum_comm,Finset.sum_congr rfl eq] at k
  simpa [B] using k

theorem demands (d : I → ℕ) (p : I → X → ℝ) (pos : ∀ i x, 0 ≤ p i x)
    (rows : ∀ i, ∑ x, p i x = d i) (cols : ∀ x, ∑ i, p i x ≤ 1) :
    ∃ f : (Σ i, Fin (d i)) → X, Injective f ∧ ∀ i, 0 < p i.1 (f i) := by
  let q (i : Σ i, Fin (d i)) (x : X) := p i.1 x / d i.1
  have nonneg (i x) : 0 ≤ q i x := div_nonneg (pos _ _) (Nat.cast_nonneg _)
  have a (i) : (∑ x, q i x) = 1 := by
    have h : 0 < d i.1 := Nat.zero_lt_of_lt i.2.isLt
    rw [show q i = fun x => p i.1 x / d i.1 from rfl,← Finset.sum_div,rows,
      div_self (by positivity)]
  have b (x) : (∑ i, q i x) ≤ 1 := by
    rw [Fintype.sum_sigma]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (cols x)
    simp only [q,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    by_cases h : d i = 0
    · simpa [h] using pos i x
    · exact (mul_div_cancel₀ _ (by exact_mod_cast h : (d i:ℝ) ≠ 0)).le
  obtain ⟨f,u,v⟩ := representatives q nonneg a b
  refine ⟨f,u,fun i => lt_of_not_ge fun h => (v i).not_ge ?_⟩
  exact div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)

end EquivariantThinning.Tori.Rounding
