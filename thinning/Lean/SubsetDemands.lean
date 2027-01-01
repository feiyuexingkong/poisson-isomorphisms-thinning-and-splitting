module

public import SubsetChoice

@[expose] public section

/-!
# Prescribed integer demands for vertices and pairs of labels
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Rounding

variable {I X : Type*} [Fintype I] [Fintype X]

variable {j : ℕ}

/-- The second assertion of Lemma 9.3 with arbitrary prescribed
recipient sets, including singletons and unordered pairs. -/
theorem subset_demands (C : X → Finset I) (d : X → ℕ) (p : X → Layer I j → ℝ)
    (pos : ∀ x s, 0 ≤ p x s) (allowed : ∀ x s, 0 < p x s → C x ⊆ s.val)
    (rows : ∀ x, ∑ s, p x s = d x) (cols : ∀ s, ∑ x, p x s ≤ 1) :
    ∃ f : (Σ x, Fin (d x)) → Layer I j, Injective f ∧ ∀ x, C x.1 ⊆ (f x).val := by
  obtain ⟨f,h,q⟩ := demands d p pos rows cols
  exact ⟨f,h,fun x => allowed _ _ (q x)⟩

/-- The selected counts are squeezed between floor and ceiling
of the average load. -/
theorem range_bound {f : X → I} (q : ∀ i k, load f i ≤ load f k + 1) (i : I) :
    Fintype.card I * load f i < Fintype.card X + Fintype.card I ∧
      Fintype.card X < Fintype.card I * (load f i + 1) := by
  have t : (∑ k, load f k) = Fintype.card X := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f),Fintype.card_sigma]
    rfl
  rw [← t]
  constructor
  · simpa [Finset.sum_add_distrib] using Finset.sum_lt_sum (s := Finset.univ)
      (fun k _ => q i k) ⟨i,Finset.mem_univ _,Nat.lt_succ_self _⟩
  · simpa using Finset.sum_lt_sum (s := Finset.univ) (fun k _ => q k i)
      ⟨i,Finset.mem_univ _,Nat.lt_succ_self _⟩

end EquivariantThinning.Tori.Rounding
