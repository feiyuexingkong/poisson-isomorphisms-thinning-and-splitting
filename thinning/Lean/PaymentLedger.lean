module

public import LargePayments

@[expose] public section

/-!
# Collecting disjoint target payments into one countable allocation
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Large
open TV Counts CircleRows Bands Rounding

variable {I : Type*} [Fintype I] {a b : ℝ} {m n r j k d t : ℕ}

structure Ledger (a b : ℝ) (P U : (I → ℕ) → Prop) (f : (I → ℕ) → (I → ℕ) → ℝ) : Prop where
  total : ∀ y, HasSum (f y) (if P y then CircleRows.weight b y else 0)
  active : ∀ y z, f y z ≠ 0 → U z ∧ Allowed a y z (f y z)
  unique : ∀ y v z, f y z ≠ 0 → f v z ≠ 0 → y = v

variable {P U : (I → ℕ) → Prop} {f : (I → ℕ) → (I → ℕ) → ℝ}

lemma Ledger.nonneg (l : Ledger a b P U f) (y z : I → ℕ) : 0 ≤ f y z := by
  by_cases h : f y z = 0
  · exact h.ge
  exact (l.active _ _ h).2.1

theorem collect (S : (I → ℕ) → Set (I → ℕ))
    (pay : ∀ y, P y → Payment a y (CircleRows.weight b y) (S y))
    (use : ∀ y z, P y → z ∈ S y → U z)
    (dis : ∀ y v z, P y → P v → z ∈ S y → z ∈ S v → y = v) :
    ∃ f, Ledger a b P U f := by
  have q (y : I → ℕ) : ∃ g, HasSum g (if P y then CircleRows.weight b y else 0) ∧
      ∀ z, g z ≠ 0 → P y ∧ z ∈ S y ∧ Allowed a y z (g z) := by
    by_cases t : P y
    · obtain ⟨g,l,e⟩ := pay y t
      rw [ite_eq_left t]
      exact ⟨g,l,fun z u => ⟨t,e _ u⟩⟩
    rw [ite_eq_right t]
    exact ⟨_,hasSum_zero,fun _ q => (q rfl).elim⟩
  choose f t u using q
  refine ⟨f,t,?_,?_⟩
  · intro y z h
    obtain ⟨p,r,m⟩ := u y z h
    exact ⟨use _ _ p r,m⟩
  · intro y v z h k
    obtain ⟨p,r,_⟩ := u y z h
    obtain ⟨e,s,_⟩ := u v z k
    exact dis _ _ _ p e r s

theorem high_ledger (w : Window (Fintype.card I) a b) :
    ∃ f, Ledger a b (high (I := I)) usable f := by
  obtain ⟨R⟩ := Rounding.anchor I (by have := w.width; omega)
  exact collect (Pools.sources R) (fun _ => Pools.large_payment R w)
    (fun _ _ => Pools.used) (fun _ _ _ => Pools.unique)

end EquivariantThinning.Tori.Large
