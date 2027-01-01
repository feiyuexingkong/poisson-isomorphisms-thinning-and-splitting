module

public import Mecke

@[expose] public section

/-!
# Insertion at an arbitrary measurable selected point
-/
open MeasureTheory Set Function ProbabilityTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson
open Config
variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E]
    {η : Measure E} [SFinite η] {r : ℝ≥0} {μ : Measure (Config E)} {A : Set E}

namespace Poisson
variable (P : Poisson η r μ) {U : Set (Config E)} {z : Config E → E}
include P

theorem select_window (mu : MeasurableSet U) (mz : Measurable z)
    (sel : ∀ x ∈ U, z x ∈ x.pts) (ma : MeasurableSet A) (ba : IsBounded A) :
    μ (U ∩ z ⁻¹' A) = r * μ.prod η
      ({p | addPoint p ∈ U ∧ z (addPoint p) = p.2} ∩ Prod.snd ⁻¹' A) := by
  let S := {q : Config E × E | q.1 ∈ U ∧ z q.1 = q.2}
  have ms : MeasurableSet S :=
    (mu.preimage measurable_fst).inter (measurableSet_eq_fun (mz.comp measurable_fst) measurable_snd)
  have h : campbell μ A S = μ (U ∩ z ⁻¹' A) := by
    rw [campbell_apply ma ba ms,← lintegral_indicator_one (μ := μ) (mu.inter (mz ma))]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ U ∩ z ⁻¹' A
    · have he : x.pts ∩ (A ∩ Prod.mk x ⁻¹' S) = {z x} := by
        ext y
        simp only [S,mem_inter_iff,mem_preimage,mem_ofPred_eq,mem_singleton_iff]
        exact ⟨fun h => h.2.2.2.symm,by rintro rfl; exact ⟨sel x hx.1,hx.2,hx.1,rfl⟩⟩
      simp only [count,he,ncard_singleton,Nat.cast_one,indicator_of_mem hx,Pi.one_apply]
    · have he : x.pts ∩ (A ∩ Prod.mk x ⁻¹' S) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro y ⟨_,hy,hux,he⟩
        exact hx ⟨hux,show z x ∈ A by rwa [he]⟩
      simp [count,he,indicator_of_notMem hx]
  have := P.prob
  have prod : μ.prod (η.restrict A) = (μ.prod η).restrict (Prod.snd ⁻¹' A) := by
    simpa only [Measure.restrict_univ,univ_prod] using
      (Measure.prod_restrict (μ := μ) (ν := η) univ A)
  rw [← h,P.mecke_window ma ba,smul_apply,smul_eq_mul,Measure.map_apply mark_meas ms,
    prod,Measure.restrict_apply (ms.preimage mark_meas)]
  rfl


omit P [StandardBorelSpace E] [Nonempty E] in
theorem sum_by_shell {X : Type*} [MeasurableSpace X] {ν : Measure X} (o : E)
    {S : Set X} (ms : MeasurableSet S) {g : X → E} (mg : Measurable g) :
    ν S = ∑' n, ν (S ∩ g ⁻¹' shell o n) := by
  have eq : S = ⋃ n, (S ∩ g ⁻¹' shell o n) := by
    ext x
    simp only [mem_iUnion,mem_inter_iff,mem_preimage,shell,mem_ofPred_eq]
    exact ⟨fun hx => ⟨_,hx,rfl⟩,by rintro ⟨_,hx,_⟩; exact hx⟩
  calc
    ν S = ν (⋃ n, (S ∩ g ⁻¹' shell o n)) := congrArg ν eq
    _ = _ := measure_iUnion (fun i j ne => disjoint_left.mpr fun _ hi hj =>
      ne (Eq.trans (show _ = i from hi.2).symm hj.2))
      (fun n => ms.inter (mg (measurable_shell o n)))

theorem selected (mu : MeasurableSet U) (mz : Measurable z)
    (sel : ∀ x ∈ U, z x ∈ x.pts) :
    μ U = r * μ.prod η {p | addPoint p ∈ U ∧ z (addPoint p) = p.2} := by
  let o := Classical.ofNonempty (α := E)
  have m : MeasurableSet {p : Config E × E | addPoint p ∈ U ∧ z (addPoint p) = p.2} :=
    (mu.preimage add_meas).inter (measurableSet_eq_fun (mz.comp add_meas) measurable_snd)
  rw [sum_by_shell o mu mz,sum_by_shell o m measurable_snd,← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => P.select_window mu mz sel (measurable_shell o n) (shell_bound o n)

end Poisson
end UniversalPoisson
