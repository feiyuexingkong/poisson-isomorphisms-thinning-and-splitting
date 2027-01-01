module

public import ProtectedLaw
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-! # From cylinder tests to a product law conditional on the exterior -/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud

variable {I X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace H]
    {μ : Measure X} [IsProbabilityMeasure μ] {κ : Measure Y} [IsProbabilityMeasure κ]

theorem times_product {ρ : Measure (I → Y)} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ s : Finset I, ∀ B : I → Set Y, (∀ i ∈ s, MeasurableSet (B i)) →
      ρ (Set.pi (s : Set I) B) = c * ∏ i ∈ s, κ (B i)) :
    ρ = c • Measure.infinitePi (fun _ => κ) := by
  by_cases hz : c = 0
  · have hu : ρ univ = 0 := by
      simpa [hz] using h ∅ (fun _ => univ) (fun _ _ => MeasurableSet.univ)
    rw [hz,zero_smul]
    ext S _
    exact measure_mono_null (subset_univ S) hu
  have he : c⁻¹ • ρ = Measure.infinitePi (fun _ => κ) := by
    apply Measure.eq_infinitePi
    intro s B mb
    rw [smul_apply,smul_eq_mul,h s B mb,← mul_assoc,ENNReal.inv_mul_cancel hz hc,one_mul]
  rw [← he,smul_smul,ENNReal.mul_inv_cancel hz hc,one_smul]

theorem cylinder_product {d : X → H} {f : X → I → Y}
    (md : Measurable d) (mf : Measurable f)
    (h : ∀ C, MeasurableSet C → ∀ s : Finset I, ∀ B : I → Set Y,
      (∀ i ∈ s, MeasurableSet (B i)) →
      μ (d ⁻¹' C ∩ f ⁻¹' Set.pi (s : Set I) B) = μ (d ⁻¹' C) * ∏ i ∈ s, κ (B i)) :
    MeasurePreserving (fun x => (d x,f x)) μ
      ((μ.map d).prod (Measure.infinitePi (fun _ => κ))) := by
  have := (Measure.isProbabilityMeasure_map_iff md.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  refine ⟨md.prodMk mf,?_⟩
  symm
  apply Measure.prod_eq
  intro C S hc hs
  let U := d ⁻¹' C
  let ρ := (μ.restrict U).map f
  have hρ (B : Set (I → Y)) (hb : MeasurableSet B) :
      ρ B = μ (U ∩ f ⁻¹' B) := by
    rw [show ρ = (μ.restrict U).map f from rfl,Measure.map_apply mf hb,
      Measure.restrict_apply (hb.preimage mf),inter_comm]
  have e : ρ = μ U • Measure.infinitePi (fun _ => κ) := by
    apply times_product (measure_ne_top _ _)
    intro J B mb
    rw [hρ _ (MeasurableSet.pi J.countable_toSet mb)]
    exact h C hc J B mb
  rw [Measure.map_apply (md.prodMk mf) (hc.prod hs),Measure.map_apply md hc]
  change μ (U ∩ f ⁻¹' S) = μ U * Measure.infinitePi (fun _ => κ) S
  rw [← hρ _ hs,e,smul_apply,smul_eq_mul]

end Homogeneous
