module

public import DeletedDescent
public import TorusPair

@[expose] public section

/-!
# Deletion from every larger sample using a randomized triple table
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

variable {F}

theorem Arcs.reduction [StandardBorelSpace S] (a : F.Arcs) (r : F.TripleRule)
    (m : ℕ) (h : 2 ≤ m) :
    ∃ T : Cloud S → Cloud S, ∃ u : Cloud S → ℝ,
      Thinning F.G T ∧ Measurable u ∧
      (∀ g ∈ F.G, ∀ c, u (c.move g) = u c) ∧
      ((iid F.law (m+1)).map sample).map (fun c => (T c,u c)) =
        ((iid F.law m).map sample).prod (volume.restrict (Ioc (0:ℝ) 1)) := by
  obtain ⟨R⟩ := a.source r h
  exact ⟨_,fun c => (R.onCloud c).2,R.cloud_thinning,measurable_snd.comp R.onCloud_meas,
    fun g hg c => by dsimp only; rw [R.onCloud_stable g hg c],R.cloud_product⟩

end Family

namespace Coordinates
open IIDCloud

variable {I D : Type*} [Fintype I] [Fintype D]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable (J : I → Finset D) (nonempty : ∀ i, (J i).Nonempty)
variable (w : I → ℝ) (pos : ∀ i, 0 < w i) (total : ∑ i, w i = 1)

/-- Lemma 6.7. Both outputs are defined on the point configuration.
The product law includes the independence of the residual uniform. -/
theorem triple_reduction (r : (family J nonempty w pos total).TripleRule)
    (m : ℕ) (h : 2 ≤ m) :
    let F := family J nonempty w pos total
    ∃ T : Cloud (X J) → Cloud (X J), ∃ u : Cloud (X J) → ℝ,
      Thinning (action J) T ∧ Measurable u ∧
      (∀ g ∈ action J, ∀ c, u (c.move g) = u c) ∧
      ((iid F.law (m+1)).map sample).map (fun c => (T c,u c)) =
        ((iid F.law m).map sample).prod (volume.restrict (Ioc (0:ℝ) 1)) :=
  (arcs J nonempty w pos total).reduction r m h

end Coordinates
end Tori
end EquivariantThinning
