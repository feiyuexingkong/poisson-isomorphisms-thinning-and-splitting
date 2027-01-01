module

public import SeedLarge

@[expose] public section

/-!
# Preparing the same two-sided count recursion with a spare seed

The order and decision are shared by both reports. Only the omitted
coordinate and hence the frame can differ. There is no independence
claim between the two reports on a given block.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  {ν : Measure S} {G : Set (S ≃ᵐ S)} {m : ℕ} {a b : ℝ}

structure Prepared [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (T : CountPlan a b m) (X : Layers ν G) (n : ℕ) : Prop where
  coh : Coherent T X n
  pair : ∃ R W, Stage ν G m (X n).f R ∧ Stage ν G m (X n).g W ∧
    ∀ x, (R x).1.1.card < n → (W x).1.1.card < n → (R x).2.1 = (W x).2.1

variable [IsProbabilityMeasure ν] [NullSingletonClass ν]
  (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
  (codes : ∀ n, m < n → Nonempty (OrderCode ν G n))
  (hm : 2 ≤ m) (ha : 0 < a) (hb : 0 < b) (T : CountPlan a b m)

include hG codes hm ha hb in
lemma prepare_step (n : ℕ) (Y : ∀ i, i < n → Layer ν G i) :
    ∃ u : Layer ν G n, ∀ X : Layers ν G, (∀ i (h : i < n), X i = Y i h) →
      X n = u → Prepared T X n := by
  classical
  have ma := T.left ha hb
  have mb := T.right ha hb
  by_cases hn : n ≤ m
  · let u : Layer ν G n := ⟨sample,fun _ => ∅, Row.keep,Row.erase,
      fun _ => Allocated.keep _,Correction.zero ν G n,Correction.zero ν G n⟩
    refine ⟨u,fun X _ hx => ⟨⟨?_,?_,?_,?_⟩,?_⟩⟩
    · rw [hx]
      exact balance_keep ma (T.intact n hn) (by rw [hx])
    · rw [hx]
      exact balance_erase mb (T.intact n hn) (by rw [hx])
    · rw [hx]
      exact fun _ _ => rfl
    · exact fun h => (hn.not_gt h).elim
    · rw [hx]
      exact ⟨_,_,stage_keep hn,stage_erase hn,fun _ _ _ => rfl⟩
  have hlt : m < n := by omega
  have hn' : 1 < n := by omega
  have : NeZero n := ⟨by omega⟩
  let A : History ν G := fun i => if h : i < n then (Y i h).A else Correction.zero ν G i
  let B : History ν G := fun i => if h : i < n then (Y i h).B else Correction.zero ν G i
  obtain ⟨C⟩ := codes n hlt
  have H := initial_terminal n
  obtain ⟨D,h⟩ := create_decision C hG ma H A B
  let u : Layer ν G n :=
    ⟨D.respond (initial n) sample,D.respond (terminal n) (fun _ => ∅),
      D.respond_row _ _ Row.keep,D.respond_row _ _ Row.erase,D.respond_pair H,
      (h.endpoint ma H).correction ma hn',
      (h.flip.endpoint mb H.swap).correction mb hn'⟩
  obtain ⟨s,hs⟩ := D.spare C hG
  refine ⟨u,fun X prev hx => ⟨⟨?_,?_,fun h => (hn h).elim,?_⟩,?_⟩⟩
  · rw [hx]
    exact h.balance ma H hn' sample (fun i hi => by simp only [A,dite_eq_left hi,prev i hi])
      (by rw [hx])
  · rw [hx]
    exact h.flip.balance mb H.swap hn' (fun _ => ∅)
      (fun i hi => by simp only [B,dite_eq_left hi,prev i hi]) (by rw [hx])
  · rw [hx]
    exact fun _ => h.entire ma H sample
  · rw [hx]
    obtain ⟨R,k,e⟩ := (firstGuide hlt).stage_with_seed hlt D hs Row.keep
    obtain ⟨W,j,f⟩ := (lastGuide hlt).stage_with_seed hlt D hs Row.erase
    exact ⟨R,W,k,j,fun x hr hw => (e x hr).trans (f x hw).symm⟩

include hG codes hm ha hb in
theorem prepared_layers : ∃ X : Layers ν G, ∀ n, Prepared T X n := by
  choose step prop using prepare_step hG codes hm ha hb T
  let X : Layers ν G := Nat.lt_wfRel.wf.fix step
  refine ⟨X,fun n => prop n (fun i _ => X i) X (fun _ _ => rfl) ?_⟩
  exact WellFounded.fix_eq Nat.lt_wfRel.wf step n

end Binary
end PoissonGroups
