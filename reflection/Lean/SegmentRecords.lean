module

public import SegmentSides

@[expose] public section

/-! # An actual two-sided iid sequence of complete records at a Palm boundary -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


variable {μ : Measure E} [IsProbabilityMeasure μ] {L R : Set E}

/-- The left blocks are read outward from the origin but the entries of
each block are written in the same spatial order on both sides. -/
def leftBlocks (L R : Set E) (x : ℕ → E) (i : ℕ) := backward (pieces R L x i)

def streams (L R : Set E) (x : ℤ → E) :=
  (leftBlocks L R (halves x).1,pieces L R (halves x).2)

def records (L R : Set E) (x : ℤ → E) := combine (streams L R x)

theorem left_stream (c : Colors μ L R) :
    letI := law_prob c
    MeasurePreserving (leftBlocks L R) (conditioned μ R) (iid ℕ (law μ L R)) := by
  let := law_prob c
  let := law_prob c.swap
  have h : MeasurePreserving (fun x : ℕ → Piece E => fun i => backward (x i))
      (iid ℕ (law μ R L)) (iid ℕ (law μ L R)) := by
    refine ⟨by fun_prop,?_⟩
    unfold iid
    rw [Measure.infinitePi_map_pi (f := fun _ => backward) _ (fun _ => backward_meas)]
    simp only [(backward_preserves c).map_eq]
  exact h.comp (stream c.swap)

theorem independent_streams (c : Colors μ L R) :
    letI := law_prob c
    MeasurePreserving (streams L R) (palm μ L R)
      ((iid ℕ (law μ L R)).prod (iid ℕ (law μ L R))) := by
  let := law_prob c
  let := conditioned_prob c
  let := conditioned_prob c.swap
  exact ((left_stream c).prod (stream c)).comp (sides_independent c)

theorem records_iid (c : Colors μ L R) :
    letI := law_prob c
    MeasurePreserving (records L R) (palm μ L R) (iid ℤ (law μ L R)) := by
  let := law_prob c
  exact (combine_iid _).comp (independent_streams c)

theorem joint_mass (c : Colors μ L R) (s : Finset ℤ) (A : ℤ → Set (Piece E))
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    palm μ L R {x | ∀ i ∈ s, records L R x i ∈ A i} = ∏ i ∈ s, law μ L R (A i) := by
  let := law_prob c
  have h := records_iid c
  change palm μ L R (records L R ⁻¹' Set.pi (↑s : Set ℤ) A) = _
  rw [← Measure.map_apply h.measurable (.pi s.countable_toSet hA),h.map_eq,
    Measure.infinitePi_pi _ hA]

end RenewalSymmetry.Segment
