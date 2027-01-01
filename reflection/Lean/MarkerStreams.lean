module

public import MarkerReverse

@[expose] public section

/-! # Two independent infinite strings of symmetric return words -/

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

def boundary (L R : Set E) : Set (ℤ → E) :=
  halves ⁻¹' (start L R ×ˢ start L R)

def palm (μ : Measure E) [IsProbabilityMeasure μ] (L R : Set E) :=
  (iid ℤ μ (boundary L R))⁻¹ • (iid ℤ μ).restrict (boundary L R)

variable {μ : Measure E} [IsProbabilityMeasure μ] {L R : Set E}

lemma boundary_meas (l : MeasurableSet L) (r : MeasurableSet R) :
    MeasurableSet (boundary L R) :=
  halves_meas ((start_meas l r).prod (start_meas l r))

lemma boundary_mass (c : Colors μ L R) :
    iid ℤ μ (boundary L R) = (μ L * μ R) * (μ L * μ R) := by
  rw [boundary,← Measure.map_apply halves_meas ((start_meas c.left c.right).prod
    (start_meas c.left c.right)),(halves_iid μ).map_eq,Measure.prod_prod,start_mass c.left c.right]

lemma boundary_ne (c : Colors μ L R) : iid ℤ μ (boundary L R) ≠ 0 := by
  rw [boundary_mass c]
  exact mul_ne_zero (mul_ne_zero c.pl c.pr) (mul_ne_zero c.pl c.pr)

theorem sides_independent (c : Colors μ L R) :
    MeasurePreserving halves (palm μ L R) ((conditioned μ L R).prod (conditioned μ L R)) := by
  have := conditioned_prob c
  refine ⟨halves_meas,(Measure.prod_eq ?_).symm⟩
  intro s t hs ht
  have e : halves ⁻¹' (s ×ˢ t) ∩ boundary L R =
      halves ⁻¹' ((s ∩ start L R) ×ˢ (t ∩ start L R)) := by
    ext x
    change ((halves x).1 ∈ s ∧ (halves x).2 ∈ t) ∧
      ((halves x).1 ∈ start L R ∧ (halves x).2 ∈ start L R) ↔
      ((halves x).1 ∈ s ∧ (halves x).1 ∈ start L R) ∧ (halves x).2 ∈ t ∧ (halves x).2 ∈ start L R
    tauto
  rw [Measure.map_apply halves_meas (hs.prod ht),palm,smul_apply,smul_eq_mul,
    Measure.restrict_apply' (boundary_meas c.left c.right),e,
    ← Measure.map_apply halves_meas ((hs.inter (start_meas c.left c.right)).prod
      (ht.inter (start_meas c.left c.right))),(halves_iid μ).map_eq,Measure.prod_prod,
    boundary_mass c,conditioned_apply c.left c.right,conditioned_apply c.left c.right,
    ENNReal.mul_inv (Or.inl (mul_ne_zero c.pl c.pr)) (Or.inr (mul_ne_zero c.pl c.pr))]
  ac_rfl

/-- The left blocks are read outward from the origin but the entries of
each block are written in the same spatial order on both sides. -/
def leftBlocks (L R : Set E) (x : ℕ → E) (i : ℕ) := backward (pieces L R x i)

def streams (L R : Set E) (x : ℤ → E) :=
  (leftBlocks L R (halves x).1,pieces L R (halves x).2)

def records (L R : Set E) (x : ℤ → E) := combine (streams L R x)

theorem left_stream (c : Colors μ L R) :
    letI := law_prob c
    MeasurePreserving (leftBlocks L R) (conditioned μ L R) (iid ℕ (law μ L R)) := by
  let := law_prob c
  have h : MeasurePreserving (fun x : ℕ → Piece E => fun i => backward (x i))
      (iid ℕ (law μ L R)) (iid ℕ (law μ L R)) := by
    refine ⟨by fun_prop,?_⟩
    unfold iid
    rw [Measure.infinitePi_map_pi (f := fun _ => backward) _ (fun _ => backward_meas)]
    simp only [(backward_preserves c).map_eq]
  exact h.comp (stream c)

theorem independent_streams (c : Colors μ L R) :
    letI := law_prob c
    MeasurePreserving (streams L R) (palm μ L R)
      ((iid ℕ (law μ L R)).prod (iid ℕ (law μ L R))) := by
  let := law_prob c
  let := conditioned_prob c
  exact ((left_stream c).prod (stream c)).comp (sides_independent c)

theorem records_iid (c : Colors μ L R) :
    letI := law_prob c
    MeasurePreserving (records L R) (palm μ L R) (iid ℤ (law μ L R)) := by
  let := law_prob c
  exact (combine_iid _).comp (independent_streams c)

end RenewalSymmetry.Marker
