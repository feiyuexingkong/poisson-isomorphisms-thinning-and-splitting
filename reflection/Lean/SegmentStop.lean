module

public import SegmentSplit

@[expose] public section

/-! # First arrival, exact finite fibers and the remaining sequence -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


def start (L : Set E) := {x : ℕ → E | x 0 ∈ L}
def hit (L R : Set E) (n : ℕ) := {x : ℕ → E | x n ∈ R ∧ x (n+1) ∈ L}
def missed (L R : Set E) := {x : ℕ → E | ∀ n, x ∉ hit L R n}

lemma start_meas {L : Set E} (l : MeasurableSet L) : MeasurableSet (start L) :=
  (measurable_pi_apply 0) l

lemma hit_meas {L R : Set E} (l : MeasurableSet L) (r : MeasurableSet R) (n : ℕ) :
    MeasurableSet (hit L R n) := by
  have ev (i : ℕ) : Measurable (fun x : ℕ → E => x i) := measurable_pi_apply _
  exact (ev n r).inter (ev (n+1) l)

lemma missed_meas {L R : Set E} (l : MeasurableSet L) (r : MeasurableSet R) :
    MeasurableSet (missed L R) := by
  rw [missed,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (hit_meas l r i).compl

omit [MeasurableSpace E] in
lemma found (L R : Set E) (x : ℕ → E) : ∃ n, x ∈ hit L R n ∨ x ∈ missed L R := by
  by_cases h : ∃ n, x ∈ hit L R n
  · exact ⟨h.choose,Or.inl h.choose_spec⟩
  exact ⟨0,Or.inr (fun n t => h ⟨n,t⟩)⟩

open Classical in
def stop (L R : Set E) (x : ℕ → E) := Nat.find (found L R x)

def cut (L R : Set E) (x : ℕ → E) := stop L R x - 1

def take (L R : Set E) (x : ℕ → E) : Piece E :=
  ⟨cut L R x,front (cut L R x+2) x⟩

def remain (L R : Set E) (x : ℕ → E) : ℕ → E := drop (cut L R x+2) x

variable {L R : Set E} {x : ℕ → E} {n : ℕ}

open Classical in
lemma cut_meas (l : MeasurableSet L) (r : MeasurableSet R) : Measurable (cut L R) := by
  have e : Measurable (stop L R) :=
    measurable_find (found L R) (fun k => (hit_meas l r k).union (missed_meas l r))
  exact (measurable_of_countable (fun n : ℕ => n-1)).comp e

lemma select_meas {X : Type*} [MeasurableSpace X] {i : (ℕ → E) → ℕ}
    (hi : Measurable i) {f : ℕ → (ℕ → E) → X} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x => f (i x) x) := by
  intro s hs
  have e : (fun x => f (i x) x) ⁻¹' s = ⋃ n, i ⁻¹' {n} ∩ f n ⁻¹' s := by
    ext x
    simp
  rw [e]
  exact MeasurableSet.iUnion fun n => (hi (measurableSet_singleton n)).inter (hf n hs)

lemma take_meas (l : MeasurableSet L) (r : MeasurableSet R) : Measurable (take L R) :=
  select_meas (cut_meas l r) (f := fun n x => (⟨n,front (n+2) x⟩ : Piece E))
    (fun n => (mk_meas n).comp (front_meas _))

lemma remain_meas (l : MeasurableSet L) (r : MeasurableSet R) : Measurable (remain L R) :=
  select_meas (cut_meas l r) (f := fun n => drop (n+2)) (fun _ => drop_meas _)

def event (L R : Set E) (n : ℕ) :=
  front (n+2) ⁻¹' good L R n ∩ drop (n+2) ⁻¹' start L

lemma event_meas (l : MeasurableSet L) (r : MeasurableSet R) (n : ℕ) :
    MeasurableSet (event L R n) :=
  (front_meas _ (good_meas l r n)).inter (drop_meas _ (start_meas l))

open Classical in
omit [MeasurableSpace E] in
lemma event_iff (d : Disjoint L R) :
    x ∈ event L R n ↔ x ∈ start L ∧ x ∉ missed L R ∧ cut L R x = n := by
  constructor
  · intro h
    have q : x ∈ hit L R (n+1) := ⟨h.1.2.1,h.2⟩
    have e : x ∉ missed L R := fun f => f _ q
    have u : stop L R x ≤ n+1 := Nat.find_min' (found L R x) (Or.inl q)
    have y : x ∈ hit L R (stop L R x) := (Nat.find_spec (found L R x)).resolve_right e
    have l : n+1 ≤ stop L R x := by
      by_contra! bad
      exact h.1.2.2 ⟨stop L R x,bad⟩ y
    exact ⟨h.1.1,e,by unfold cut;omega⟩
  rintro ⟨s,e,c⟩
  have y : x ∈ hit L R (stop L R x) := (Nat.find_spec (found L R x)).resolve_right e
  have q : stop L R x ≠ 0 := by
    intro bad
    rw [bad] at y
    exact Set.disjoint_left.mp d s y.1
  have v : stop L R x = n+1 := by unfold cut at c;omega
  rw [v] at y
  refine ⟨⟨s,y.1,?_⟩,y.2⟩
  intro i u
  have h : x ∈ hit L R i.val := u
  have t : stop L R x ≤ i.val := Nat.find_min' (found L R x) (Or.inl h)
  omega

end RenewalSymmetry.Segment
