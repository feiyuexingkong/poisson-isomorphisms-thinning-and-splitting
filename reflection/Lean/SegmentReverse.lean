module

public import SegmentStream
public import Mathlib.Data.Fin.Rev

@[expose] public section

/-! # Reversing finite records and reading the left half in spatial order -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


def turn {k : ℕ} (x : Fin k → E) (i : Fin k) := x i.rev
def backward (x : Piece E) : Piece E := ⟨x.1,turn x.2⟩

omit [MeasurableSpace E] in
lemma turn_twice {k : ℕ} (x : Fin k → E) : turn (turn x) = x := by
  ext i
  rw [turn,turn,Fin.rev_rev]

omit [MeasurableSpace E] in
lemma backward_twice (x : Piece E) : backward (backward x) = x := by
  rcases x with ⟨k,x⟩
  simp only [backward,turn_twice]

@[fun_prop]
lemma turn_meas (k : ℕ) : Measurable (turn (k := k) (E := E)) := by
  unfold turn
  fun_prop

lemma sigma_meas {X : Type*} [MeasurableSpace X] {f : Piece E → X}
    (h : ∀ n : ℕ, Measurable (fun x : Fin (n+2) → E => f ⟨n,x⟩)) : Measurable f := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mpr fun n => h n hs

@[fun_prop]
lemma backward_meas : Measurable (backward (E := E)) :=
  sigma_meas fun n => (mk_meas n).comp (turn_meas _)

variable {μ : Measure E} [IsProbabilityMeasure μ] {L R : Set E}

omit [MeasurableSpace E] in
lemma good_turn {n : ℕ} (x : Fin (n+2) → E) (h : x ∈ good L R n) :
    turn x ∈ good R L n := by
  refine ⟨?_,?_,?_⟩
  · simpa [turn] using h.2.1
  · simpa [turn] using h.1
  intro i t
  rw [turn,turn,Fin.rev_castSucc,Fin.rev_succ] at t
  exact h.2.2 i.rev ⟨t.2,t.1⟩

omit [MeasurableSpace E] in
lemma preimage_good_turn (L R : Set E) (n : ℕ) :
    turn ⁻¹' good L R n = good R L n := by
  ext x
  exact ⟨fun h => turn_twice x ▸ good_turn (turn x) h,good_turn x⟩

lemma turn_preserves (μ : Measure E) [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving turn (finite μ k) (finite μ k) := by
  refine ⟨turn_meas _,?_⟩
  rw [show finite μ k = iid (Fin k) μ from (Measure.infinitePi_eq_pi _).symm]
  exact Measure.map_infinitePi_infinitePi_of_inj Fin.rev_involutive.injective

theorem backward_preserves (c : Colors μ L R) :
    MeasurePreserving backward (law μ R L) (law μ L R) := by
  refine ⟨backward_meas,?_⟩
  ext A a
  rw [Measure.map_apply backward_meas a,law,law,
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

end RenewalSymmetry.Segment
