module

public import MarkerStreams

@[expose] public section

/-! # Concatenation and exact marker positions -/

open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Marker

open RenewalSymmetry.Segment (Piece mk_meas front drop front_meas drop_meas product
  iid finite Colors select_meas halves combine halves_iid halves_meas combine_iid
  backward backward_meas backward_twice turn turn_preserves sigma_meas relabel reflected
  offset accumulated acc_step offset_step offset_zero offset_mono cover stitch stitch_point
  stitch_meas stitch_roll stitch_pos duration duration_meas mirror which which_spec)


variable {E : Type*}

lemma iterate_remain (L R : Set E) (x : ℕ → E) (n j : ℕ) :
    (remain L R)^[n] x j = x (accumulated (pieces L R x) n + j) := by
  induction n generalizing j with
  | zero => simp [accumulated]
  | succ n ih =>
    rw [iterate_succ_apply',remain,drop,ih,acc_step,← Nat.add_assoc]
    rfl

lemma read_piece (L R : Set E) (x : ℕ → E) (n : ℕ) (i : Fin ((pieces L R x n).1+2)) :
    (pieces L R x n).2 i = x (accumulated (pieces L R x) n + i.val) :=
  iterate_remain L R x n i.val

lemma pointwise (L R : Set E) (x : ℤ → E) (i : ℤ)
    (j : Fin ((records L R x i).1 + 2)) :
    (records L R x i).2 j = x (offset (records L R x) i + (j.val:ℤ)) := by
  cases i with
  | ofNat n =>
    let s := pieces L R (halves x).2
    change (s n).2 j = x ((accumulated s n : ℤ) + (j.val:ℤ))
    rw [← Int.natCast_add]
    exact read_piece L R (halves x).2 n j
  | negSucc n =>
    let s := pieces L R (halves x).1
    let t := leftBlocks L R (halves x).1
    have e : accumulated t (n+1) = accumulated s n + ((s n).1 + 2) := by
      rw [acc_step];rfl
    change (s n).2 j.rev = x (-(accumulated t (n+1) : ℤ) + (j.val:ℤ))
    have q : Int.negSucc (accumulated s n + j.rev.val) =
        -(accumulated t (n+1) : ℤ) + (j.val:ℤ) := by
      rw [e,Fin.val_rev]
      have ej : (records L R x (Int.negSucc n)).1 = (s n).1 := rfl
      have hj : j.val < (s n).1 + 2 := j.isLt
      omega
    rw [← q]
    exact read_piece L R (halves x).1 n j.rev

theorem stitch_records (L R : Set E) (x : ℤ → E) : stitch (records L R x) = x := by
  let y := records L R x
  funext z
  let i := which y z
  have a : offset y i ≤ z ∧ z < offset y (i+1) := which_spec y z
  rw [offset_step] at a
  let j : Fin ((y i).1+2) := ⟨(z - offset y i).toNat, by omega⟩
  have eq : offset y i + (j.val:ℤ) = z := by simp only [j];omega
  rw [← eq,stitch_point]
  exact pointwise L R x i j


variable [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {L R : Set E}
def admissible (L R : Set E) := {p : Piece E | p.2 ∈ good L R p.1}

lemma admissible_meas (l : MeasurableSet L) (r : MeasurableSet R) :
    MeasurableSet (admissible L R) :=
  MeasurableSpace.measurableSet_iInf.mpr fun n => good_meas l r n

omit [IsProbabilityMeasure μ] in
lemma admissible_ae (c : Colors μ L R) : ∀ᵐ p ∂law μ L R, p ∈ admissible L R := by
  rw [law,Measure.ae_sum_iff]
  intro n
  apply (ae_map_iff (p := fun p : Piece E => p ∈ admissible L R)
    (mk_meas n).aemeasurable (admissible_meas c.left c.right)).mpr
  exact ae_restrict_mem (good_meas c.left c.right n)

theorem stitch_preserves (c : Colors μ L R) :
    letI := law_prob c
    MeasurePreserving stitch (iid ℤ (law μ L R)) (palm μ L R) := by
  let := law_prob c
  have h := records_iid c
  refine ⟨stitch_meas,?_⟩
  have e : stitch ∘ records L R = id := funext (stitch_records L R)
  rw [← h.map_eq,Measure.map_map stitch_meas h.measurable,e,Measure.map_id]


def edge (L R : Set E) (x : ℤ → E) (z : ℤ) :=
  (x (z-1) ∈ L ∧ x (z-2) ∈ R) ∧ (x z ∈ L ∧ x (z+1) ∈ R)

open RenewalSymmetry.Palm.Line (roll)
omit [MeasurableSpace E] in
lemma edge_iff (x : ℤ → E) (z : ℤ) : edge L R x z ↔ roll z x ∈ boundary L R := by
  change _ ↔ ((x (z+(-1)) ∈ L ∧ x (z+(-2)) ∈ R) ∧ (x (z+0) ∈ L ∧ x (z+1) ∈ R))
  simp [edge,sub_eq_add_neg]

variable {y : ℤ → Piece E}

omit [MeasurableSpace E] in
lemma value_at (i : ℤ) (j : ℕ) (hj : j < (y i).1+2) (z : ℤ)
    (hz : offset y i + j = z) :
    stitch y z = (y i).2 ⟨j,hj⟩ := by
  rw [← hz]
  exact stitch_point y i ⟨j,hj⟩

omit [MeasurableSpace E] in
lemma at_cut (g : ∀ i, y i ∈ admissible L R) (i : ℤ) :
    edge L R (stitch y) (offset y i) := by
  have e := offset_step y (i-1)
  rw [sub_add_cancel] at e
  rw [edge, value_at (i-1) ((y (i-1)).1+1) (by omega) _ (by omega),
    value_at (i-1) (y (i-1)).1 (by omega) _ (by omega),
    value_at i 0 (by omega) _ (by omega), value_at i 1 (by omega) _ (by omega)]
  exact ⟨⟨(g (i-1)).2.1.2,(g (i-1)).2.1.1⟩,(g i).1⟩

omit [MeasurableSpace E] in
lemma between_cuts (d : Disjoint L R) (g : ∀ i, y i ∈ admissible L R) (i z : ℤ)
    (l : offset y i < z) (r : z < offset y (i+1)) : ¬edge L R (stitch y) z := by
  rw [offset_step] at r
  rintro ⟨⟨h1,h2⟩,h0,h3⟩
  by_cases fst : z = offset y i + 1
  · rw [value_at i 1 (by omega) _ (by omega)] at h0
    exact disjoint_left.mp d h0 (g i).1.2
  by_cases last : z = offset y i + (y i).1 + 1
  · rw [value_at i (y i).1 (by omega) _ (by omega)] at h1
    exact disjoint_left.mp d h1 (g i).2.1.1
  let n := (z - offset y i - 2).toNat
  have size : n+3 < (y i).1+2 := by unfold n; omega
  have nn : offset y i + (n:ℤ) = z-2 := by unfold n; omega
  rw [value_at i n (by omega) _ nn] at h2
  rw [value_at i (n+1) (by omega) _ (by omega)] at h1
  rw [value_at i (n+2) (by omega) _ (by omega)] at h0
  rw [value_at i (n+3) (by omega) _ (by omega)] at h3
  exact (g i).2.2 n size ⟨h2,h1,h0,h3⟩

theorem exact_boundaries (c : Colors μ L R) :
    letI := law_prob c
    ∀ᵐ y ∂iid ℤ (law μ L R), ∀ z : ℤ,
      roll z (stitch y) ∈ boundary L R ↔ z ∈ range (offset y) := by
  let := law_prob c
  have a : ∀ᵐ y ∂iid ℤ (law μ L R), ∀ i, y i ∈ admissible L R :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval_infinitePi (fun _ : ℤ => law μ L R) i).quasiMeasurePreserving.ae
        (admissible_ae c)
  filter_upwards [a] with y hy
  intro z
  rw [← edge_iff]
  constructor
  · intro hz
    obtain ⟨i,l,u⟩ := cover y z
    rcases l.eq_or_lt with e | e
    · exact ⟨i,e⟩
    exact False.elim (between_cuts c.disjoint hy i z e u hz)
  rintro ⟨i,rfl⟩
  exact at_cut hy _

end RenewalSymmetry.Marker
