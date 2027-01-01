module

public import SegmentCover
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

/-! # Reflection preserves the law of a single complete segment -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


variable {F : Type*} [MeasurableSpace F]

def relabel (f : E → F) (x : Piece E) : Piece F := ⟨x.1, f ∘ x.2⟩
def reflected (f : E → E) (x : Piece E) := backward (relabel f x)

variable {L R : Set E} {L' R' : Set F} {f : E → F}

lemma relabel_meas (mf : Measurable f) : Measurable (relabel f) :=
  sigma_meas fun n => (mk_meas n).comp (show Measurable (fun x : Fin (n+2) → E => f ∘ x)
    from measurable_pi_iff.mpr fun _ => mf.comp (measurable_pi_apply _))

omit [MeasurableSpace E] [MeasurableSpace F] in
lemma preimage_relabel (a : f ⁻¹' L' = L) (b : f ⁻¹' R' = R) (n : ℕ) :
    (fun x : Fin (n+2) → E => f ∘ x) ⁻¹' good L' R' n = good L R n := by
  subst L R
  rfl

theorem relabel_law {μ : Measure E} {ν : Measure F} [IsProbabilityMeasure ν]
    (c : Colors ν L' R') (m : MeasurePreserving f μ ν)
    (a : f ⁻¹' L' = L) (b : f ⁻¹' R' = R) :
    MeasurePreserving (relabel f) (law μ L R) (law ν L' R') := by
  have z := relabel_meas m.measurable
  refine ⟨z,?_⟩
  ext A h
  rw [Measure.map_apply z h,law,law,
    Measure.sum_apply _ (z h),Measure.sum_apply _ h]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (mk_meas n) (z h),Measure.map_apply (mk_meas n) h,
    Measure.restrict_apply (mk_meas n (z h)),Measure.restrict_apply (mk_meas n h)]
  have d : MeasurePreserving (fun x : Fin (n+2) → E => f ∘ x)
      (finite μ (n+2)) (finite ν (n+2)) :=
    measurePreserving_pi _ _ (f := fun _ => f) (fun _ => m)
  have e := d.measure_preimage ((mk_meas n h).inter
    (good_meas c.left c.right n)).nullMeasurableSet
  rw [Set.preimage_inter,preimage_relabel a b] at e
  exact e

theorem reflection_law {μ : Measure E} [IsProbabilityMeasure μ] {φ : E → E}
    (c : Colors μ L R) (m : MeasurePreserving φ μ μ)
    (a : φ ⁻¹' L = R) (b : φ ⁻¹' R = L) :
    MeasurePreserving (reflected φ) (law μ L R) (law μ L R) :=
  (backward_preserves c).comp (relabel_law c.swap m b a)

omit [MeasurableSpace E] in
lemma reflected_involutive {φ : E → E} (h : Involutive φ) : Involutive (reflected φ) := by
  rintro ⟨n,x⟩
  change (⟨n,fun i => φ (φ (x i.rev.rev))⟩ : Piece E) = ⟨n,x⟩
  have d : (fun i : Fin (n+2) => φ (φ (x i.rev.rev))) = x := by
    ext i
    rw [Fin.rev_rev,h]
  rw [d]

def duration (len : E → ℝ) (x : Piece E) := ∑ i, len (x.2 i)

lemma duration_meas {len : E → ℝ} (h : Measurable len) : Measurable (duration len) := by
  apply sigma_meas
  intro n
  change Measurable (fun x : Fin (n+2) → E => ∑ i, len (x i))
  fun_prop

omit [MeasurableSpace E] in
lemma duration_reflected {len : E → ℝ} {φ : E → E} (h : ∀ v, len (φ v) = len v)
    (x : Piece E) : duration len (reflected φ x) = duration len x := by
  rcases x with ⟨n,x⟩
  change (∑ i : Fin (n+2), len (φ (x i.rev))) = ∑ i, len (x i)
  simp_rw [h]
  exact Equiv.sum_comp Fin.revPerm (fun i => len (x i))

end RenewalSymmetry.Segment
