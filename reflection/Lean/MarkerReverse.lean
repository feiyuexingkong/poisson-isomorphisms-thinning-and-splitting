module

public import MarkerMass

@[expose] public section

/-! # The reflected word has the same restricted product law -/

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


def pieces (L R : Set E) (x : ℕ → E) (i : ℕ) : Piece E :=
  take L R ((remain L R)^[i] x)

variable {μ : Measure E} [IsProbabilityMeasure μ] {L R : Set E}

lemma pieces_meas (l : MeasurableSet L) (r : MeasurableSet R) : Measurable (pieces L R) :=
  measurable_pi_iff.mpr fun i => (take_meas l r).comp ((remain_meas l r).iterate i)

def run (L R : Set E) (k : ℕ) (t : ℕ → Set (Piece E)) :=
  {x : ℕ → E | ∀ i < k, pieces L R x i ∈ t i}

omit [IsProbabilityMeasure μ] in
lemma run_meas (c : Colors μ L R) (k : ℕ) {t : ℕ → Set (Piece E)} (ht : ∀ i, MeasurableSet (t i)) :
    MeasurableSet (run L R k t) := by
  have e : run L R k t = pieces L R ⁻¹' Set.pi (↑(Finset.range k) : Set ℕ) t := by
    ext x
    simp [run]
  rw [e]
  exact pieces_meas c.left c.right
    (MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => ht i))

omit [MeasurableSpace E] in
lemma run_step (L R : Set E) (k : ℕ) (t : ℕ → Set (Piece E)) :
    run L R (k+1) t = (fun x => (take L R x,remain L R x)) ⁻¹'
      (t 0 ×ˢ run L R k (fun i => t (i+1))) := by
  ext x
  change (∀ i < k+1, pieces L R x i ∈ t i) ↔
    take L R x ∈ t 0 ∧ ∀ i < k, pieces L R (remain L R x) i ∈ t (i+1)
  have e (i : ℕ) : pieces L R x (i+1) = pieces L R (remain L R x) i := by
    rw [pieces,iterate_succ_apply,pieces]
  constructor
  · intro h
    exact ⟨h 0 (by omega),fun i hi => e i ▸ h (i+1) (by omega)⟩
  rintro ⟨a,b⟩ (_|i) hi
  · exact a
  rw [e]
  exact b i (by omega)

lemma run_mass (c : Colors μ L R) (k : ℕ) (t : ℕ → Set (Piece E)) (ht : ∀ i, MeasurableSet (t i)) :
    conditioned μ L R (run L R k t) = ∏ i ∈ Finset.range k, law μ L R (t i) := by
  have := conditioned_prob c
  induction k generalizing t with
  | zero =>
    rw [show run L R 0 t = univ by ext;simp [run],measure_univ]
    simp
  | succ k ih =>
    rw [run_step,first_rectangle c (ht 0) (run_meas c k (t := fun i => t (i+1)) (fun _ => ht _)),
      ih _ (fun _ => ht _),Finset.prod_range_succ',mul_comm]

theorem stream (c : Colors μ L R) :
    letI := law_prob c
    MeasurePreserving (pieces L R) (conditioned μ L R) (iid ℕ (law μ L R)) := by
  let := law_prob c
  refine ⟨pieces_meas c.left c.right,Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  let k := s.sup id + 1
  let f := fun i => if i ∈ s then t i else Set.univ
  have hf (i) : MeasurableSet (f i) := by
    unfold f
    split
    · exact ht i (by assumption)
    exact MeasurableSet.univ
  have sub : s ⊆ Finset.range k := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have q : pieces L R ⁻¹' Set.pi (↑s : Set ℕ) t = run L R k f := by
    ext x
    change (∀ i ∈ s, pieces L R x i ∈ t i) ↔ ∀ i < k, pieces L R x i ∈ f i
    constructor
    · intro h i _
      unfold f
      split
      · exact h i (by assumption)
      exact mem_univ _
    intro h i hi
    simpa [f,hi] using h i (Finset.mem_range.mp (sub hi))
  rw [Measure.map_apply (pieces_meas c.left c.right) (MeasurableSet.pi s.countable_toSet ht),
    q,run_mass c k f hf]
  rw [← Finset.prod_subset sub (f := fun i => law μ L R (f i)) (by
    intro i _ e
    simp [f,e])]
  exact Finset.prod_congr rfl fun i hi => by simp [f,hi]


omit [MeasurableSpace E] in
lemma good_turn {n : ℕ} (x : Fin (n+2) → E) (h : x ∈ good L R n) :
    turn x ∈ good L R n := by
  have rev (i j : Fin (n+2)) (e : i.val + j.val = n+1) : turn x i = x j := by
    have k : i.rev = j := Fin.ext (by rw [Fin.val_rev]; omega)
    simp only [turn,k]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · simpa [turn] using h.2.1.2
  · rw [rev _ ⟨n,by omega⟩ (by simp;omega)]
    exact h.2.1.1
  · rw [rev _ 1 (by simp)]
    exact h.1.2
  · simpa [turn] using h.1.1
  intro i ei a
  apply h.2.2 (n-2-i) (by omega)
  rcases a with ⟨a,b,c,d⟩
  rw [rev _ ⟨n-2-i+3,by omega⟩ (by simp only;omega)] at a
  rw [rev _ ⟨n-2-i+2,by omega⟩ (by simp only;omega)] at b
  rw [rev _ ⟨n-2-i+1,by omega⟩ (by simp only;omega)] at c
  rw [rev _ ⟨n-2-i,by omega⟩ (by simp only;omega)] at d
  exact ⟨d,c,b,a⟩

omit [MeasurableSpace E] in
lemma preimage_good_turn (L R : Set E) (n : ℕ) :
    turn ⁻¹' good L R n = good L R n := by
  ext x
  exact ⟨fun h => Segment.turn_twice x ▸ good_turn (turn x) h,good_turn x⟩

theorem backward_preserves (c : Colors μ L R) :
    MeasurePreserving backward (law μ L R) (law μ L R) := by
  refine ⟨backward_meas,?_⟩
  ext A a
  rw [Measure.map_apply backward_meas a,law,
    Measure.sum_apply _ (backward_meas a), Measure.sum_apply _ a]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (mk_meas n) (backward_meas a),Measure.map_apply (mk_meas n) a,
    Measure.restrict_apply (mk_meas n (backward_meas a)),Measure.restrict_apply (mk_meas n a)]
  have t := turn_preserves μ (n+2)
  have e := t.measure_preimage ((mk_meas n a).inter
    (good_meas c.left c.right n)).nullMeasurableSet
  rw [Set.preimage_inter,preimage_good_turn] at e
  exact e

end RenewalSymmetry.Marker
