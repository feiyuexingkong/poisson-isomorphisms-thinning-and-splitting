module

public import SegmentStitch

@[expose] public section

/-! # Measurable inverse of the iid segment extraction -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


omit [MeasurableSpace E] in
lemma eq_iff_get (p q : Piece E) :
    p = q ↔ p.1 = q.1 ∧ ∀ n : ℕ, get n p = get n q := by
  refine ⟨by rintro rfl;exact ⟨rfl,fun _ => rfl⟩,?_⟩
  rcases p with ⟨i,p⟩
  rcases q with ⟨j,q⟩
  rintro ⟨rfl,h⟩
  congr 1
  ext k
  exact (get_val ⟨i,p⟩ k).symm.trans ((h k.val).trans (get_val ⟨i,q⟩ k))

lemma piece_eq_event [MeasurableEq E] {X : Type*} [MeasurableSpace X]
    {p q : X → Piece E} (a : Measurable p) (b : Measurable q) :
    MeasurableSet {x | p x = q x} := by
  simp_rw [eq_iff_get]
  have first := measurableSet_eq_fun (size_meas.comp a) (size_meas.comp b)
  have coords : MeasurableSet {x | ∀ n : ℕ, get n (p x) = get n (q x)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_eq_fun ((get_meas n).comp a)
      ((get_meas n).comp b)
  exact first.inter coords

variable {μ : Measure E} [IsProbabilityMeasure μ] {L R : Set E}

theorem stitch_preserves (c : Colors μ L R) :
    letI := law_prob c
    MeasurePreserving stitch (iid ℤ (law μ L R)) (palm μ L R) := by
  let := law_prob c
  have h := records_iid c
  refine ⟨stitch_meas,?_⟩
  have e : stitch ∘ records L R = id := funext (stitch_records L R)
  rw [← h.map_eq,Measure.map_map stitch_meas h.measurable,e,Measure.map_id]

theorem records_stitch [MeasurableEq E] (c : Colors μ L R) :
    letI := law_prob c
    ∀ᵐ y ∂iid ℤ (law μ L R), records L R (stitch y) = y := by
  let := law_prob c
  have h := records_iid c
  rw [← h.map_eq]
  have event : MeasurableSet {y | records L R (stitch y) = y} := by
    have e : {y | records L R (stitch y) = y} =
        {y | ∀ i, records L R (stitch y) i = y i} := Set.ext fun _ => funext_iff
    rw [e,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => piece_eq_event
      ((measurable_pi_apply i).comp (h.measurable.comp stitch_meas)) (measurable_pi_apply i)
  apply (ae_map_iff h.aemeasurable event).mpr
  exact ae_of_all _ fun x => by rw [stitch_records]

end RenewalSymmetry.Segment
