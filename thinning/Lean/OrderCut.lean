module

public import OrderPairs

@[expose] public section

/-!
# Equivariant fixed-size thinning with a separate uniform seed
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Ordering
open Cube

variable {S : Type*} [MeasurableSpace S] {n : ℕ}
variable {ν : Measure S} [IsProbabilityMeasure ν] {G : Set (S ≃ᵐ S)}
variable {E : P n → Set (Fin n → S)} {v : (Fin n → S) → ℝ}

variable [StandardBorelSpace S]

namespace Ordered

variable (r : Ordered ν G n) {k : ℕ} (h : k < n)

def keep (a : Cloud S) : Cloud S := if a ∈ r.D then sample (take h.le (r.L a)) else ∅

lemma valid : Thinning G (r.keep h) := by
  refine ⟨Measurable.ite r.md (measurable_sample.comp (((mp_take ν h.le).measurable).comp r.ml))
    measurable_const,?_,?_⟩
  · intro a
    by_cases u : a ∈ r.D
    · rw [keep,ite_eq_left u]
      obtain ⟨_,p,q⟩ := r.enumerates _ u
      exact (sample_take h.le p).trans (by rw [q])
    rw [keep,ite_eq_right u]
    exact empty_subset _
  · intro g hg a
    by_cases u : a ∈ r.D
    · rw [keep,keep,ite_eq_left u,ite_eq_left ((r.stable g hg a).mpr u),r.equiv g hg _ u]
      exact move_sample _ _
    · rw [keep,keep,ite_eq_right u,ite_eq_right (mt (r.stable g hg a).mp u)]
      exact (move_empty _).symm

theorem keep_product : ((iid ν n).map sample).map (fun a => (r.keep h a,r.U a)) =
    ((iid ν k).map sample).prod unitLaw := by
  have e : (fun a => (r.keep h a,r.U a)) =ᵐ[(iid ν n).map sample]
      Prod.map sample (id (α := ℝ)) ∘ (fun a => (take h.le (r.L a),r.U a)) := by
    filter_upwards [r.full] with a ha
    exact Prod.ext (ite_eq_left ha) rfl
  have m : Measurable fun a => (take h.le (r.L a),r.U a) :=
    ((mp_take ν h.le).measurable.comp r.ml).prodMk r.mu
  rw [Measure.map_congr e,← Measure.map_map (measurable_sample.prodMap measurable_id) m,
    r.law h,← Measure.map_prod_map _ _ measurable_sample measurable_id,Measure.map_id]

lemma keep_law : ((iid ν n).map sample).map (r.keep h) = (iid ν k).map sample := by
  have a := congrArg (Measure.map Prod.fst) (r.keep_product h)
  rw [Measure.map_map measurable_fst ((r.valid h).meas.prodMk r.mu)] at a
  have p : IsProbabilityMeasure unitLaw := ⟨by
    rw [unitLaw,Measure.restrict_apply_univ,Real.volume_Icc]
    norm_num⟩
  rw [Measure.map_fst_prod] at a
  simpa only [Function.comp_def,measure_univ,one_smul] using a

end Ordered

end Ordering
end EquivariantThinning
