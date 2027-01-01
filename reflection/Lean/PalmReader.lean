module

public import PalmSeparation

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Completion

open scoped Classical

variable {A : Type*} {P : ℕ → A → Prop}

def succeeds (P : ℕ → A → Prop) : Set A := {x | ∃ n, P n x}

lemma available (P : ℕ → A → Prop) (x : A) : ∃ n, P n x ∨ x ∉ succeeds P := by
  by_cases h : x ∈ succeeds P
  · obtain ⟨n,hn⟩ := h
    exact ⟨n,Or.inl hn⟩
  · exact ⟨0,Or.inr h⟩

def first (P : ℕ → A → Prop) (x : A) : ℕ := Nat.find (available P x)

lemma first_le {x : A} {n : ℕ} (h : P n x) : first P x ≤ n :=
  Nat.find_min' _ (Or.inl h)

lemma first_pass {x : A} (h : x ∈ succeeds P) : P (first P x) x :=
  (Nat.find_spec (available P x)).resolve_right (fun hn => hn h)

lemma first_eq {x y : A} (h : x ∈ succeeds P)
    (e : ∀ j ≤ first P x, P j x ↔ P j y) : first P x = first P y := by
  have hy : P (first P x) y := (e _ le_rfl).mp (first_pass h)
  have le := first_le hy
  exact le_antisymm (first_le ((e _ le).mpr (first_pass ⟨_,hy⟩))) le

variable [MeasurableSpace A]

lemma succeeds_meas (m : ∀ n, MeasurableSet {x | P n x}) : MeasurableSet (succeeds P) := by
  rw [succeeds,Set.ofPred_exists]
  exact MeasurableSet.iUnion m

lemma first_meas (m : ∀ n, MeasurableSet {x | P n x}) : Measurable (first P) :=
  measurable_find (available P) fun k => (m k).union (succeeds_meas m).compl

/-- A partial local value and a test which can fail on an exceptional input.
No constraint is imposed on the fallback value. -/
structure Reader (V : View A) (Y : Type*) [MeasurableSpace Y] where
  value : A → Y
  success : Set A
  radius : A → ℕ
  value_meas : Measurable value
  success_meas : MeasurableSet success
  radius_meas : Measurable radius
  determines : ∀ x ∈ success, ∀ y, V.agree (radius x) x y → value x = value y

variable {X B Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace B] [MeasurableSpace.CountablySeparated B]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- Find the first Borel certificate. The source X for the typical samples
can differ from the space A of arbitrary completions. -/
theorem reader {V : View A} {w : ℕ → A → B} (mw : ∀ n, Measurable (w n))
    (down : ∀ n x y, V.agree n x y → ∀ j ≤ n, w j x = w j y)
    {a : X → A} (ma : Measurable a) {S : Set X} (ms : MeasurableSet S)
    {f : X → Y} (mf : Measurable f)
    {C : ℕ → Set X} (mc : ∀ n, MeasurableSet (C n)) (cs : ∀ n, C n ⊆ S)
    (covers : ∀ x ∈ S, ∃ n, x ∈ C n)
    (h : ∀ n, ∀ x ∈ C n, ∀ y ∈ S, w n (a x) = w n (a y) → f x = f y) :
    ∃ R : Reader V Y, ∀ x ∈ S, a x ∈ R.success ∧ R.value (a x) = f x := by
  choose g U mg mU hits correct using
    fun n => certify ((mw n).comp ma) mf ms (mc n) (cs n) (h n)
  let p (n : ℕ) (x : A) := w n x ∈ U n
  have mp : ∀ n, MeasurableSet {x | p n x} := fun n => mw n (mU n)
  let out (x : A) := g (first p x) (w (first p x) x)
  have mo : Measurable out := by
    have aux : Measurable (fun q : ℕ × A => g q.1 (w q.1 q.2)) :=
      measurable_from_prod_countable_right (fun n => (mg n).comp (mw n))
    exact aux.comp ((first_meas mp).prodMk measurable_id)
  refine ⟨⟨out,succeeds p,first p,mo,succeeds_meas mp,first_meas mp,?_⟩,?_⟩
  · intro x hx y hxy
    have eq := down _ _ _ hxy
    have he : first p x = first p y := first_eq hx (fun j hj => by simp only [p, eq j hj])
    change g (first p x) (w (first p x) x) = g (first p y) (w (first p y) y)
    rw [← he, eq _ le_rfl]
  · intro x hx
    obtain ⟨n,hn⟩ := covers x hx
    have ha : a x ∈ succeeds p := ⟨n,hits n x hn⟩
    exact ⟨ha,correct _ x hx (first_pass ha)⟩

end Completion
end RenewalSymmetry.Palm
