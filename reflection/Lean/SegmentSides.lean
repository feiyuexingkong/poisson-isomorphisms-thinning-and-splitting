module

public import SegmentReverse

@[expose] public section

/-! # Conditioning the two-sided iid input on the boundary at the origin -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


def halves (x : ℤ → E) : (ℕ → E) × (ℕ → E) :=
  (fun i => x (.negSucc i),fun i => x (.ofNat i))

def combine (x : (ℕ → E) × (ℕ → E)) : ℤ → E
  | .negSucc n => x.1 n
  | .ofNat n => x.2 n

omit [MeasurableSpace E] in
lemma combine_halves : (combine (E := E)) ∘ halves = id := by
  ext x (i|i) <;> rfl

@[fun_prop]
lemma halves_meas : Measurable (halves (E := E)) := by
  unfold halves
  fun_prop

@[fun_prop]
lemma combine_meas : Measurable (combine (E := E)) := by
  apply measurable_pi_iff.mpr
  intro i
  cases i <;> simp only [combine] <;> fun_prop

lemma halves_iid (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving halves (iid ℤ μ) ((iid ℕ μ).prod (iid ℕ μ)) :=
  two_maps μ (u := Int.negSucc) (v := Int.ofNat)
    (by intro i j h; cases h;rfl) (by intro i j h; cases h;rfl)
    (by intro i j h;cases h)

lemma combine_iid (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving combine ((iid ℕ μ).prod (iid ℕ μ)) (iid ℤ μ) := by
  refine ⟨combine_meas,?_⟩
  rw [← (halves_iid μ).map_eq,Measure.map_map combine_meas halves_meas,
    combine_halves,Measure.map_id]

/-- Coordinate i denotes the gap from point i to point i+1. -/
def boundary (L R : Set E) : Set (ℤ → E) := {x | x (-1) ∈ R ∧ x 0 ∈ L}

def palm (μ : Measure E) [IsProbabilityMeasure μ] (L R : Set E) :=
  (iid ℤ μ (boundary L R))⁻¹ • (iid ℤ μ).restrict (boundary L R)

variable {μ : Measure E} [IsProbabilityMeasure μ] {L R : Set E}

lemma boundary_meas (l : MeasurableSet L) (r : MeasurableSet R) :
    MeasurableSet (boundary L R) :=
  halves_meas ((start_meas r).prod (start_meas l))

lemma boundary_mass (c : Colors μ L R) : iid ℤ μ (boundary L R) = μ R * μ L := by
  change iid ℤ μ (halves ⁻¹' ((start R) ×ˢ (start L))) = _
  rw [← Measure.map_apply halves_meas ((start_meas c.right).prod (start_meas c.left)),
    (halves_iid μ).map_eq,Measure.prod_prod,start_mass c.right,start_mass c.left]

lemma palm_prob (c : Colors μ L R) : IsProbabilityMeasure (palm μ L R) := by
  constructor
  rw [palm,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel (by rw [boundary_mass c];exact mul_ne_zero c.pr c.pl)
      (measure_ne_top _ _)]

theorem sides_independent (c : Colors μ L R) :
    MeasurePreserving halves (palm μ L R) ((conditioned μ R).prod (conditioned μ L)) := by
  have := conditioned_prob c
  have := conditioned_prob c.swap
  refine ⟨halves_meas,(Measure.prod_eq ?_).symm⟩
  intro s t hs ht
  have e : halves ⁻¹' (s ×ˢ t) ∩ boundary L R =
      halves ⁻¹' ((s ∩ start R) ×ˢ (t ∩ start L)) := by
    ext x
    change ((halves x).1 ∈ s ∧ (halves x).2 ∈ t) ∧
      ((halves x).1 ∈ start R ∧ (halves x).2 ∈ start L) ↔
      ((halves x).1 ∈ s ∧ (halves x).1 ∈ start R) ∧ (halves x).2 ∈ t ∧ (halves x).2 ∈ start L
    tauto
  rw [Measure.map_apply halves_meas (hs.prod ht),palm,smul_apply,smul_eq_mul,
    Measure.restrict_apply' (boundary_meas c.left c.right),e,
    ← Measure.map_apply halves_meas ((hs.inter (start_meas c.right)).prod
      (ht.inter (start_meas c.left))),(halves_iid μ).map_eq,Measure.prod_prod,
    boundary_mass c,conditioned_apply c.right,conditioned_apply c.left,
    ENNReal.mul_inv (Or.inl c.pr) (Or.inr c.pl)]
  ac_rfl

end RenewalSymmetry.Segment
