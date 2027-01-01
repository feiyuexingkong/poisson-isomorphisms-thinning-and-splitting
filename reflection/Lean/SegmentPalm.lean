module

public import SegmentCoordinates
public import PalmReference

@[expose] public section

/-! # The boundary Palm roof is the duration of the actual first record -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*}


open RenewalSymmetry.Palm.Line

variable {L R : Set E} {x : Series E}

lemma edge_iff (z : ℤ) : edge L R x z ↔ roll z x ∈ boundary L R := by
  simp only [edge,roll,boundary,mem_ofPred_eq,add_zero,sub_eq_add_neg]

theorem next_boundary (h : ∀ i, records L R x i ∈ admissible L R) :
    successor (boundary L R) x = offset (records L R x) 1 := by
  have q := (offset_mono (records L R x)) (show (0:ℤ) < 1 by decide)
  rw [offset_zero] at q
  apply successor_eq q ((edge_iff _).mp (start_edge h _))
  intro j hj hj'
  by_contra! e
  exact no_internal h 0 j (by simpa using hj) (by simpa using e) ((edge_iff _).mpr hj')

theorem reach_duration (len : E → ℝ) (h : ∀ i, records L R x i ∈ admissible L R) :
    reach len (boundary L R) x = roof (duration len) (records L R x) := by
  rw [reach,next_boundary h,records_pos,pos_one]

variable [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

lemma palm_pointed (μ : Measure E) [IsProbabilityMeasure μ] (L R : Set E) :
    palm μ L R = pointed μ (boundary L R) := by
  unfold pointed Palm.normalize
  rw [Measure.restrict_apply_univ]
  rfl

theorem pointed_iid (c : Colors μ L R) :
    letI := law_prob c
    MeasurePreserving (records L R) (pointed μ (boundary L R))
      (Palm.Line.iid (law μ L R)) := by
  rw [← palm_pointed]
  exact records_iid c

theorem pointed_roof (c : Colors μ L R) (len : E → ℝ) :
    reach len (boundary L R) =ᵐ[pointed μ (boundary L R)]
      roof (duration len) ∘ records L R := by
  rw [← palm_pointed]
  exact (records_admissible c).mono fun _ h => reach_duration len h

end RenewalSymmetry.Segment
