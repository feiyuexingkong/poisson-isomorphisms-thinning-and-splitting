module

public import SegmentReflect
public import SegmentPalm

@[expose] public section

/-! # Symmetric BA|AB markers on unmarked gaps -/

open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Marker

open RenewalSymmetry.Segment (Piece mk_meas front drop front_meas drop_meas product
  iid finite Colors select_meas halves combine halves_iid halves_meas combine_iid
  backward backward_meas backward_twice turn turn_preserves sigma_meas relabel reflected
  offset accumulated acc_step offset_step offset_zero offset_mono cover stitch stitch_point
  stitch_meas stitch_roll stitch_pos duration duration_meas mirror )


variable {E : Type*} [MeasurableSpace E]

/-- L means A, the inner colour. R means B, the outer colour. -/
def start (L R : Set E) := {x : ℕ → E | x 0 ∈ L ∧ x 1 ∈ R}
def hit (L R : Set E) (n : ℕ) := {x : ℕ → E |
  x n ∈ R ∧ x (n+1) ∈ L ∧ x (n+2) ∈ L ∧ x (n+3) ∈ R}
def missed (L R : Set E) := {x : ℕ → E | ∀ n, x ∉ hit L R n}

def good (L R : Set E) (n : ℕ) : Set (Fin (n+2) → E) :=
  {x | (x 0 ∈ L ∧ x 1 ∈ R) ∧
    (x ⟨n,by omega⟩ ∈ R ∧ x (Fin.last _) ∈ L) ∧
    ∀ (i : ℕ) (e : i+3 < n+2), ¬(x ⟨i,by omega⟩ ∈ R ∧ x ⟨i+1,by omega⟩ ∈ L ∧
      x ⟨i+2,by omega⟩ ∈ L ∧ x ⟨i+3,e⟩ ∈ R)}

def law (μ : Measure E) (L R : Set E) : Measure (Piece E) :=
  Measure.sum fun n : ℕ =>
    ((finite μ (n+2)).restrict (good L R n)).map (fun x => (⟨n,x⟩ : Piece E))

variable {L R : Set E}
lemma start_meas (l : MeasurableSet L) (r : MeasurableSet R) : MeasurableSet (start L R) := by
  have ev (i : ℕ) : Measurable (fun x : ℕ → E => x i) := measurable_pi_apply _
  exact (ev 0 l).inter (ev 1 r)

lemma hit_meas (l : MeasurableSet L) (r : MeasurableSet R) (n : ℕ) :
    MeasurableSet (hit L R n) := by
  have ev (i : ℕ) : Measurable (fun x : ℕ → E => x i) := measurable_pi_apply _
  exact (ev n r).inter ((ev (n+1) l).inter ((ev (n+2) l).inter (ev (n+3) r)))

lemma good_meas (l : MeasurableSet L) (r : MeasurableSet R) (n : ℕ) :
    MeasurableSet (good L R n) := by
  have ev (i : Fin (n+2)) : Measurable (fun x : Fin (n+2) → E => x i) := measurable_pi_apply _
  have aux : MeasurableSet {x : Fin (n+2) → E | ∀ (i : ℕ) (e : i+3 < n+2),
      ¬(x ⟨i,by omega⟩ ∈ R ∧ x ⟨i+1,by omega⟩ ∈ L ∧ x ⟨i+2,by omega⟩ ∈ L ∧ x ⟨i+3,e⟩ ∈ R)} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro h
    exact ((ev ⟨i,by omega⟩ r).inter ((ev ⟨i+1,by omega⟩ l).inter
      ((ev ⟨i+2,by omega⟩ l).inter (ev ⟨i+3,h⟩ r)))).compl
  exact ((ev 0 l).inter (ev 1 r)).inter (((ev ⟨n,by omega⟩ r).inter (ev (Fin.last _) l)).inter aux)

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

def cut (L R : Set E) (x : ℕ → E) := stop L R x

def take (L R : Set E) (x : ℕ → E) : Piece E :=
  ⟨cut L R x,front (cut L R x+2) x⟩

def remain (L R : Set E) (x : ℕ → E) : ℕ → E := drop (cut L R x+2) x

variable {x : ℕ → E} {n : ℕ}

open Classical in
lemma cut_meas (l : MeasurableSet L) (r : MeasurableSet R) : Measurable (cut L R) := by
  have e : Measurable (stop L R) :=
    measurable_find (found L R) (fun k => (hit_meas l r k).union (missed_meas l r))
  exact e

lemma take_meas (l : MeasurableSet L) (r : MeasurableSet R) : Measurable (take L R) :=
  select_meas (cut_meas l r) (f := fun n x => (⟨n,front (n+2) x⟩ : Piece E))
    (fun n => (mk_meas n).comp (front_meas _))

lemma remain_meas (l : MeasurableSet L) (r : MeasurableSet R) : Measurable (remain L R) :=
  select_meas (cut_meas l r) (f := fun n => drop (n+2)) (fun _ => drop_meas _)

def event (L R : Set E) (n : ℕ) :=
  front (n+2) ⁻¹' good L R n ∩ drop (n+2) ⁻¹' start L R

lemma event_meas (l : MeasurableSet L) (r : MeasurableSet R) (n : ℕ) :
    MeasurableSet (event L R n) :=
  (front_meas _ (good_meas l r n)).inter (drop_meas _ (start_meas l r))


open Classical in
omit [MeasurableSpace E] in
lemma event_iff (d : Disjoint L R) :
    x ∈ event L R n ↔ x ∈ start L R ∧ x ∉ missed L R ∧ cut L R x = n := by
  constructor
  · intro h
    have q : x ∈ hit L R n := ⟨h.1.2.1.1,h.1.2.1.2,h.2.1,h.2.2⟩
    have e : x ∉ missed L R := fun f => f n q
    have u : stop L R x ≤ n := Nat.find_min' (found L R x) (Or.inl q)
    have y : x ∈ hit L R (stop L R x) := (Nat.find_spec (found L R x)).resolve_right e
    have t : n ≤ stop L R x := by
      by_contra! bad
      by_cases sm : stop L R x + 3 < n+2
      · exact h.1.2.2 _ sm y
      have yn := y.2.1
      rw [show stop L R x+1 = n by omega] at yn
      exact disjoint_left.mp d yn q.1
    exact ⟨⟨h.1.1.1,h.1.1.2⟩,e,le_antisymm u t⟩
  rintro ⟨s,e,c⟩
  have y : x ∈ hit L R (cut L R x) := (Nat.find_spec (found L R x)).resolve_right e
  rw [c] at y
  refine ⟨⟨⟨s.1,s.2⟩,⟨y.1,y.2.1⟩,?_⟩,⟨y.2.2.1,y.2.2.2⟩⟩
  intro i hi h
  have q : x ∈ hit L R i := h
  have t : cut L R x ≤ i := Nat.find_min' (found L R x) (Or.inl q)
  omega

end RenewalSymmetry.Marker
