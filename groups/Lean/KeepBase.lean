module

public import IsoAt

@[expose] public section

/-!
# Mixing isomorphisms over public data

The parameter may have an arbitrary measurable space. The inverse does
not have to be supplied as a measurable function of that parameter.
-/

open MeasureTheory Set Function ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory
noncomputable section
namespace UniversalPoisson

variable {T X Y : Type*} [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]

def keepFirst (F : T × X → Y) (z : T × X) : T × Y := (z.1,F z)

theorem keeping {F : T × X → Y} (mf : Measurable F) {μ : Measure T} [SFinite μ]
    {ν : Measure X} [IsProbabilityMeasure ν] {ρ : Measure Y} [IsProbabilityMeasure ρ]
    (h : ∀ᵐ t ∂μ, MeasurePreserving (fun x => F (t,x)) ν ρ) :
    MeasurePreserving (keepFirst F) (μ.prod ν) (μ.prod ρ) := by
  have m : Measurable (keepFirst F) := measurable_fst.prodMk mf
  refine ⟨m,?_⟩
  ext B hb
  rw [Measure.map_apply m hb,Measure.prod_apply (m hb),Measure.prod_apply hb]
  apply lintegral_congr_ae
  filter_upwards [h] with t ht
  rw [← ht.map_eq,Measure.map_apply ht.measurable (measurable_prodMk_left hb)]
  rfl

end UniversalPoisson
