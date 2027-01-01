module

public import SlotBalance

@[expose] public section

/-!
# Equal fractional loads give an integral choice with discrepancy at most one
-/
open Set Function
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Rounding

variable {I X : Type*} [Fintype I] [Fintype X]

variable {p : X → I → ℝ} {u : ℝ} {k d : ℕ}

def load (g : X → I) (i : I) := Fintype.card {x // g x = i}

omit [Fintype I] in
lemma upper (f : X ⊕ Fin d → I × Option (Fin k)) (h : Injective f) (i : I) :
    load (fun x => (f (.inl x)).1) i ≤ k+1 := by
  let v : {x // (f (.inl x)).1 = i} → Option (Fin k) := fun x => (f (.inl x.val)).2
  have t : Injective v := by
    intro x y e
    exact Subtype.ext (Sum.inl.inj (h (Prod.ext (x.property.trans y.property.symm) e)))
  simpa only [load,Fintype.card_option,Fintype.card_fin] using Fintype.card_le_of_injective v t

lemma lower (f : X ⊕ Fin d → I × Option (Fin k)) (h : Surjective f)
    (m : ∀ x, 0 < place p u k d x (f x)) (i : I) :
    k ≤ load (fun x => (f (.inl x)).1) i := by
  have e (j : Fin k) : ∃ x : X, f (.inl x) = (i,some j) := by
    obtain ⟨x,t⟩ := h (i,some j)
    rcases x with x|x
    · exact ⟨_,t⟩
    · have z := m (.inr x)
      rw [t] at z
      exact (lt_irrefl 0 z).elim
  choose x t using e
  let v : Fin k → {x // (f (.inl x)).1 = i} := fun j => ⟨x j,congrArg Prod.fst (t j)⟩
  have q : Injective v := by
    intro j l a
    have g : x j = x l := congrArg Subtype.val a
    have w := t j
    rw [g,t l] at w
    exact Option.some.inj (congrArg Prod.snd w.symm)
  simpa only [load,Fintype.card_fin] using Fintype.card_le_of_injective v q

theorem balanced (pos : ∀ x i, 0 ≤ p x i)
    (rows : ∀ x, ∑ i, p x i = 1) (cols : ∀ i, ∑ x, p x i = u)
    (hm : (0:ℝ) < Fintype.card I) (hu : 0 < u) :
    ∃ g : X → I, (∀ x, 0 < p x (g x)) ∧
      (∀ i, ⌊u⌋₊ ≤ load g i ∧ load g i ≤ ⌊u⌋₊+1) ∧
      ∀ i j, load g i ≤ load g j + 1 := by
  obtain ⟨d,f,h,z⟩ := slot_bijection pos rows cols hm hu (Nat.floor_le hu.le)
    (Nat.lt_floor_add_one u)
  refine ⟨fun x => (f (.inl x)).1,?_,fun i => ⟨lower f h.2 z i,upper f h.1 i⟩,
    fun i j => (upper f h.1 i).trans (Nat.add_le_add_right (lower f h.2 z j) _)⟩
  intro x
  have t := z (.inl x)
  change 0 < p x (f (.inl x)).1
  cases eq : f (.inl x) with
  | mk i s =>
    rw [eq] at t
    exact lt_of_le_of_ne (pos x i) fun e => by simp [place,← e] at t

end EquivariantThinning.Tori.Rounding
