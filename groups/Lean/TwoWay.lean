module

public import IsoTools

@[expose] public section

/-!
# Mutually inverse maps with both push-forwards specified
-/

open MeasureTheory Set Filter Function UniversalPoisson

noncomputable section
namespace Homogeneous

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} {f : X → Y} {g : Y → X}
  {v : Y → Z} {w : Z → Y}


structure TwoWay (μ : Measure X) (ν : Measure Y) (f : X → Y) (g : Y → X) : Prop where
  direct : MeasurePreserving f μ ν
  reverse : MeasurePreserving g ν μ
  left : ∀ᵐ x ∂μ, g (f x) = x
  right : ∀ᵐ y ∂ν, f (g y) = y

namespace TwoWay

theorem of_left [MeasurableEq Y] (hf : MeasurePreserving f μ ν) (mg : Measurable g)
    (e : ∀ᵐ x ∂μ, g (f x) = x) : TwoWay μ ν f g := by
  have a : IsoAt μ ν f := ⟨hf,g,mg,e⟩
  refine ⟨hf,(a.reverse_of_left mg e).mp,e,?_⟩
  rw [← hf.map_eq]
  apply (ae_map_iff hf.measurable.aemeasurable
    (measurableSet_eq_fun (hf.measurable.comp mg) measurable_id)).mpr
  exact e.mono fun _ h => congrArg f h

theorem symm (h : TwoWay μ ν f g) : TwoWay ν μ g f :=
  ⟨h.reverse,h.direct,h.right,h.left⟩

theorem then_map (a : TwoWay μ ν f g) (b : TwoWay ν ρ v w) :
    TwoWay μ ρ (v ∘ f) (g ∘ w) := by
  refine ⟨b.direct.comp a.direct,a.reverse.comp b.reverse,?_,?_⟩
  · filter_upwards [a.left,a.direct.quasiMeasurePreserving.ae b.left] with x hx hy
    simp only [comp_apply,hy,hx]
  filter_upwards [b.right,b.reverse.quasiMeasurePreserving.ae a.right] with x hx hy
  simp only [comp_apply,hy,hx]

theorem flip (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] :
    TwoWay (μ.prod ν) (ν.prod μ) Prod.swap Prod.swap :=
  ⟨(IsoAt.swap _ _).mp,(IsoAt.swap _ _).mp,Eventually.of_forall fun _ => rfl,
    Eventually.of_forall fun _ => rfl⟩

end TwoWay
end Homogeneous
