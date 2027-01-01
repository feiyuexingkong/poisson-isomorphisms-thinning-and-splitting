module

public import Signal

@[expose] public section

/-!
# Building the layers with paired perturbations

The current layer still supplies its own correction from the endpoint
event. Only earlier layers whose endpoint charge is zero can carry an
extra term, and the opposite marginal is unaffected.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open FinitePoissonSplitting

noncomputable section
namespace PoissonGroups
namespace Signal

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {G : Set (S ≃ᵐ S)}
  {a b : ℝ} {m : ℕ}

structure Tuned (R : Signal a b m) (C : History ν G) (X : Layers ν G) (n : ℕ) : Prop where
  left : Balance (R.tune C (fun i => (X i).A) n) (expTerm (a+b))
    (fun i => Real.exp b * expTerm a i) R.h.plan.t (X n).f
  right : Balance (fun i => (X i).B) (expTerm (a+b)) (fun j => Real.exp a * expTerm b j)
    (fun i j => R.h.plan.t j i) (X n).g
  keep : n ≤ m → ∀ x, (X n).f x = sample x
  whole : m < n → Entire ν (expTerm (a+b) n) (R.h.plan.t n 0) (X n).f
  high : a < n → ∀ x, (X n).A.v x = 0

variable [MeasurableEq S] [IsProbabilityMeasure ν] [NullSingletonClass ν]
  (R : Signal a b m) (W : History ν G)
  (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
  (codes : ∀ n, m < n → Nonempty (OrderCode ν G n))

include hG codes in
lemma layer_step (n : ℕ) (Y : ∀ i, i < n → Layer ν G i) :
    ∃ u : Layer ν G n, ∀ X : Layers ν G, (∀ i (h : i < n), X i = Y i h) →
      X n = u → Tuned R W X n := by
  classical
  have ma := R.h.plan.left R.h.cpos R.h.dpos
  have mb := R.h.plan.right R.h.cpos R.h.dpos
  have hm := R.h.cutoff
  by_cases hn : n ≤ m
  · let u : Layer ν G n := ⟨sample,fun _ => ∅, Row.keep,Row.erase,
      fun _ => Allocated.keep _,Correction.zero ν G n,Correction.zero ν G n⟩
    refine ⟨u,fun X _ hx => ⟨?_,?_,?_,?_,?_⟩⟩
    · rw [hx]
      exact balance_keep ma (R.h.plan.intact n hn) (by rw [R.tune_self,hx])
    · rw [hx]
      exact balance_erase mb (R.h.plan.intact n hn) (by rw [hx])
    · rw [hx]
      exact fun _ _ => rfl
    · exact fun h => (hn.not_gt h).elim
    · rw [hx]
      exact fun _ _ => rfl
  have hlt : m < n := by omega
  have hn' : 1 < n := by omega
  have : NeZero n := ⟨by omega⟩
  let A : History ν G := fun i => if h : i < n then (Y i h).A else Correction.zero ν G i
  let B : History ν G := fun i => if h : i < n then (Y i h).B else Correction.zero ν G i
  obtain ⟨C⟩ := codes n hlt
  have H := initial_terminal n
  obtain ⟨D,h⟩ := create_decision C hG ma H (R.tune W A n) B
  let u : Layer ν G n :=
    ⟨D.respond (initial n) sample,D.respond (terminal n) (fun _ => ∅),
      D.respond_row _ _ Row.keep,D.respond_row _ _ Row.erase,D.respond_pair H,
      (h.endpoint ma H).correction ma hn',
      (h.flip.endpoint mb H.swap).correction mb hn'⟩
  refine ⟨u,fun X prev hx => ⟨?_,?_,fun h => (hn h).elim,?_,?_⟩⟩
  · rw [hx]
    exact h.balance ma H hn' sample
      (fun i hi => R.tune_eq W (by simp only [A,dite_eq_left hi,prev i hi]))
      (by rw [R.tune_self,hx])
  · rw [hx]
    exact h.flip.balance mb H.swap hn' (fun _ => ∅)
      (fun i hi => by simp only [B,dite_eq_left hi,prev i hi]) (by rw [hx])
  · rw [hx]
    exact fun _ => h.entire ma H sample
  · rw [hx]
    intro big x
    have zero : R.h.plan.t n 0 = 0 := R.h.adjusted_left _ big
    change (h.endpoint ma H).value (Q := fun i => Real.exp b * expTerm a i) x = 0
    simp [Endpoint.value,zero]

include hG codes in
theorem layers : ∃ X : Layers ν G, ∀ n, Tuned R W X n := by
  choose step prop using layer_step R W hG codes
  let X : Layers ν G := Nat.lt_wfRel.wf.fix step
  refine ⟨X,fun n => prop n (fun i _ => X i) X (fun _ _ => rfl) ?_⟩
  exact WellFounded.fix_eq Nat.lt_wfRel.wf step n

end Signal
end PoissonGroups
