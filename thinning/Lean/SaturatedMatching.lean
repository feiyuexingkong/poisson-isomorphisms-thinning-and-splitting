module

public import SmallEdges

@[expose] public section

/-!
# A saturated matching cannot have an isolated label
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

variable {F} {h : I → I → I}

lemma saturated_weight (a : F.Endpoint h) (b : F.MatchingCut h)
    (s : F.beta = 1/4) (B : Finset I)
    (k : ∀ i j, F.edge i j → (i ∈ B ↔ h i j = i)) :
    F.weight B = 1/2 := by
  have l := b B
  rw [cross_all a k,s] at l
  nlinarith only [l,sq_nonneg (F.weight B - 1/2)]

theorem Matching.saturated (m : F.Matching) (s : F.beta = 1/4) (k : I)
    (z : ∀ i, ¬ F.edge k i) : ¬ F.FullTest := by
  rintro ⟨g,a,b⟩
  have u : k ∉ F.chosen g := by simp [chosen,z]
  have p := saturated_weight a b s (F.chosen g) (fun _ _ e => m.mem_chosen e)
  have q := saturated_weight a b s (insert k (F.chosen g)) (by
    intro i j e
    have n : i ≠ k := fun w => z j (w ▸ e)
    simpa [n] using (m.mem_chosen (h := g) e))
  rw [weight,Finset.sum_insert u] at q
  rw [weight] at p
  linarith only [p,q,F.pos k]

end Family
end Tori
end EquivariantThinning
