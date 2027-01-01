module

public import ProductCut
public import ChannelSplit

@[expose] public section

/-!
# Composition of an equivariant row rule and a marked deletion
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

abbrev Routing (I S : Type*) := (I → Cloud S) → Cloud S

structure VectorRule (K : Routing I S) : Prop where
  meas : Measurable K
  sub : ∀ (C : Cloud S) X, (∀ i, X i ⊆ F.parts C i) → K X ⊆ C
  equiv : ∀ g ∈ F.G, ∀ X : I → Cloud S, K (fun i => (X i).move g) = (K X).move g

lemma merge_rule : F.VectorRule F.merge :=
  ⟨F.merge_meas,fun _ _ h => F.merge_sub h,fun _ h => F.merge_move h⟩

lemma empty_rule : F.VectorRule (fun _ => ∅) :=
  ⟨measurable_const,fun _ _ _ => empty_subset _,fun g _ _ => (move_empty g).symm⟩

lemma eval_rule {T : Cloud S → Cloud S} (h : Thinning F.G T) (i : I) :
    F.VectorRule (T ∘ Function.eval i) := by
  refine ⟨h.meas.comp (measurable_pi_apply _),?_,fun g hg x => h.equiv g hg _⟩
  intro C X u y hy
  exact ((F.mem_parts C i y).mp (u i (h.sub (X i) hy))).1

structure MarkedDrop (z y : I → ℕ) where
  D : (I → Cloud S) → (I → Cloud S)
  U : (I → Cloud S) → ℝ
  md : Measurable D
  mu : Measurable U
  sub : ∀ X i, D X i ⊆ X i
  move : ∀ g ∈ F.G, ∀ X : I → Cloud S, D (fun i => (X i).move g) = fun i => (D X i).move g
  stable : ∀ g ∈ F.G, ∀ X : I → Cloud S, U (fun i => (X i).move g) = U X
  law : ∀ A B, MeasurableSet A → MeasurableSet B →
    (F.conditional z).real (U ⁻¹' A ∩ D ⁻¹' B) = unitLaw.real A * (F.conditional y).real B

variable [StandardBorelSpace S]

open Rounding

theorem marked_drop {y : I → ℕ} {i : I}
    (o : Ordered (F.comp i) F.G (y i+1)) :
    Nonempty (F.MarkedDrop (duplicate y i) y) := by
  let T := o.keep (Nat.lt_succ_self (y i))
  have t : Thinning F.G T := o.valid _
  refine ⟨⟨changed i T,o.U ∘ Function.eval i,change_meas _ t.meas,
    o.mu.comp (measurable_pi_apply i),?_,?_,fun g hg X => o.invariant g hg (X i),?_⟩⟩
  · intro X j
    by_cases e : j = i
    · simpa [changed,e] using t.sub (X i)
    rw [changed,ite_eq_right e]
    exact Finset.Subset.refl _
  · intro g hg X
    funext j
    by_cases e : j = i <;> simp [changed,e,t.equiv g hg]
  · exact fun _ _ md mb => F.cut_real y i t.meas o.mu md mb (o.keep_product _)


end Family
end Tori
end EquivariantThinning
