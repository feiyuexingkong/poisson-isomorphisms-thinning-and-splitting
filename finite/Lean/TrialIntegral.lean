module

public import TrialWeights

@[expose] public section

/-!
# The two marginal identities for a trial

A successful candidate removes a prescribed amount of the discrepancy
created by the corresponding endpoint. The other output and the
ordinary assignments have the original conditional positions.
-/
open MeasureTheory Set Filter Function Real IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {n : ℕ} {P : ℝ}
  {L R : Side n} {t : Slot n → ℝ} {U : Set (Cloud S)}

structure Moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ) (m : ℝ) : Prop where
  integrable : Integrable (fun x => g x * f x) μ
  value : ∫ x, g x * f x ∂μ = m

namespace Moment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℝ} {u v : ℝ}

lemma plus (a : Moment μ f g u) (b : Moment μ f h v) :
    Moment μ f (fun x => g x + h x) (u+v) := by
  constructor
  · simp only [add_mul]
    exact a.integrable.add b.integrable
  · simp only [add_mul]
    rw [integral_add a.integrable b.integrable,a.value,b.value]

lemma minus (a : Moment μ f g u) (b : Moment μ f h v) :
    Moment μ f (fun x => g x - h x) (u-v) := by
  constructor
  · simp only [sub_mul]
    exact a.integrable.sub b.integrable
  · simp only [sub_mul]
    rw [integral_sub a.integrable b.integrable,a.value,b.value]

lemma scale (a : Moment μ f g u) (s : ℝ) :
    Moment μ f (fun x => s*g x) (s*u) := by
  constructor
  · simp only [mul_assoc]
    exact a.integrable.const_mul s
  · rw [← a.value]
    simp only [mul_assoc,integral_const_mul]

lemma changeValue (a : Moment μ f g u) (e : u = v) : Moment μ f g v := e ▸ a

end Moment

variable [MeasurableEq S] [IsProbabilityMeasure ν]

lemma constant_score {j : ℕ} (d : Port j n) (hu : MeasurableSet U) (s : ℝ) :
    Moment (iid ν n) (fun x => score U (x ∘ d)) (fun _ => s) (s * base ν U j) := by
  constructor
  · exact (EquivariantThinning.Boxes.int_bdd
      ((score_meas hu).comp (proj_meas d)) (fun _ => score_bound _ _)).const_mul _
  · rw [integral_const_mul,Correction.proj_integral d (score_meas hu)]
    rfl

namespace Attempt
variable (A : Attempt ν L R)

lemma success_own (hu : MeasurableSet U) (k : Slot n) :
    Moment (iid ν n) (fun x => score U (x ∘ L.port k)) (A.success k)
      (A.paid k * base ν U (L.size k) - A.take k * A.mask.excessIntegral U) := by
  by_cases e : k = A.candidate.idx
  · subst k
    let d := L.port A.candidate.idx
    have h : Moment (iid ν n) (fun x => score U (x ∘ d)) (A.mask.view A.candidate.e)
        (A.r * base ν U (L.size A.candidate.idx) + A.mask.excessIntegral U) := by
      refine ⟨integral_bdd_mul (A.mask.view_meas _) (A.mask.view_norm _)
        ((score_meas hu).comp (proj_meas d)) (fun _ => score_bound _ _),?_⟩
      have e : ∀ x : Tuple S n, score U (x ∘ d) = score U (x ∘ A.candidate.e) :=
        fun x => congrArg (hit U) (A.candidate.owns x)
      simp_rw [e,A.candidate.dim]
      exact A.mask.seen_score _ hu
    exact (((constant_score d hu 1).minus h).scale (A.take A.candidate.idx)).changeValue (by unfold paid; ring)
  have z : A.take k = 0 := ite_eq_right e
  unfold success
  simpa only [paid,z,zero_mul,sub_zero] using
    (constant_score (ν := ν) (L.port k) hu 0)

lemma success_other (hu : MeasurableSet U) (k : Slot n) :
    Moment (iid ν n) (fun x => score U (x ∘ R.port k)) (A.success k)
      (A.paid k * base ν U (R.size k)) := by
  by_cases e : k = A.candidate.idx
  · subst k
    let d := R.port A.candidate.idx
    let i : Fin A.m := ⟨0,lt_trans (by decide) A.mask.size⟩
    have h : Moment (iid ν n) (fun x => score U (x ∘ d)) (A.mask.view A.candidate.e)
        (A.r * base ν U (R.size A.candidate.idx)) :=
      ⟨integral_bdd_mul (A.mask.view_meas _) (A.mask.view_norm _)
        ((score_meas hu).comp (proj_meas d)) (fun _ => score_bound _ _),
        A.mask.hidden_score _ _ hu (i := i) (fun a => (A.candidate.other i a).symm)⟩
    exact (((constant_score d hu 1).minus h).scale (A.take A.candidate.idx)).changeValue (by unfold paid; ring)
  have z : A.take k = 0 := ite_eq_right e
  unfold success
  simpa only [paid,z,zero_mul] using (constant_score (ν := ν) (R.port k) hu 0)

lemma failure_moment {j : ℕ} (d : Port j n) (hu : MeasurableSet U)
    (h : ∃ i, ∀ a, d a ≠ (A.candidate.e.trans A.candidate.σ.toEmbedding) i) :
    Moment (iid ν n) (fun x => score U (x ∘ d)) A.failure
      (A.price * (A.r * base ν U j)) := by
  obtain ⟨i,hi⟩ := h
  have v : Moment (iid ν n) (fun x => score U (x ∘ d))
      (A.mask.view (A.candidate.e.trans A.candidate.σ.toEmbedding)) (A.r * base ν U j) :=
    ⟨integral_bdd_mul (A.mask.view_meas _) (A.mask.view_norm _)
      ((score_meas hu).comp (proj_meas d)) (fun _ => score_bound _ _),
      A.mask.hidden_score _ _ hu hi⟩
  exact v.scale A.price

end Attempt

namespace Admissible
variable {A : Attempt ν L R} {B : Attempt ν R L} (h : Admissible P t A B)

include h in
theorem weight_integral (hu : MeasurableSet U) (k : Slot n)
    (_hl : 0 < (L.size k).val) (hr : 0 < (R.size k).val) :
    (∫ x, weight P t A B k x * score U (x ∘ L.port k) ∂iid ν n) =
      t k * base ν U (L.size k) - A.take k * A.mask.excessIntegral U := by
  have a := A.success_own hu k
  have b := B.success_other hu k
  have f := A.failure_moment _ hu (A.candidate.hideL k hr)
  have g := B.failure_moment _ hu (B.candidate.hideR k hr)
  have d := constant_score (ν := ν) (L.port k) hu (P - (A.price + B.price))
  have q := (a.plus b).plus (((d.plus f).plus g).scale (portion P t A B k))
  refine q.value.trans ?_
  have m : portion P t A B k * (P - (A.cost + B.cost)) = t k - (A.paid k + B.paid k) :=
    div_mul_cancel₀ _ h.space.ne'
  unfold Attempt.cost at m
  linarith [congrArg (fun x => x * base ν U (L.size k)) m]

end Admissible

end Trial
end FinitePoissonSplitting
