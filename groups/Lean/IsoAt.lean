module

public import IndependentPartition

@[expose] public section

/-!
# Isomorphism criteria on standard Borel probability spaces

The good set need not be measurable. The inverse is only required
to invert the map almost everywhere for the particular source law.
-/
open MeasureTheory Set Function ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace UniversalPoisson

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} {f : X → Y} {g : Y → Z}

theorem decode_when_inj [StandardBorelSpace X] [MeasurableSpace.CountablySeparated Y]
    [IsProbabilityMeasure μ] (mf : Measurable f)
    {p : X → Prop} (h : ∀ᵐ x ∂μ, p x)
    (inj : ∀ x, p x → ∀ y, p y → f x = f y → x = y) :
    ∃ d : Y → X, Measurable d ∧ ∀ᵐ x ∂μ, d (f x) = x := by
  obtain ⟨N,hn,mn,zn⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let S := Nᶜ
  have hs : ∀ᵐ x ∂μ, x ∈ S := by
    rw [ae_iff]
    simpa [S] using zn
  have hp (x : S) : p x := by
    by_contra hx
    exact x.property (hn hx)
  obtain ⟨x,hx⟩ := hs.exists
  have : Nonempty S := ⟨⟨x,hx⟩⟩
  let : StandardBorelSpace S := mn.compl.standardBorel
  have e : MeasurableEmbedding (fun z : S => f z) :=
    (mf.comp measurable_subtypeVal).measurableEmbedding
      (fun a b he => Subtype.ext (inj _ (hp a) _ (hp b) he))
  refine ⟨fun y => (e.invFun y).val,measurable_subtypeVal.comp e.measurable_invFun,?_⟩
  filter_upwards [hs] with z hz
  exact congrArg Subtype.val (e.leftInverse_invFun ⟨z,hz⟩)

structure IsoAt (μ : Measure X) (ν : Measure Y) (f : X → Y) : Prop where
  mp : MeasurePreserving f μ ν
  inverse : ∃ d : Y → X, Measurable d ∧ ∀ᵐ x ∂μ, d (f x) = x

namespace IsoAt

theorem comp (hg : IsoAt ν ρ g) (hf : IsoAt μ ν f) : IsoAt μ ρ (g ∘ f) := by
  obtain ⟨s,ms,hs⟩ := hf.inverse
  obtain ⟨t,mt,ht⟩ := hg.inverse
  refine ⟨hg.mp.comp hf.mp,s ∘ t,ms.comp mt,?_⟩
  filter_upwards [hs,hf.mp.quasiMeasurePreserving.ae ht] with x hx he
  simp only [comp_apply,he,hx]

theorem symmetric [MeasurableEq Y] (h : IsoAt μ ν f) :
    ∃ d : Y → X, IsoAt ν μ d ∧ (∀ᵐ x ∂μ, d (f x) = x) ∧
      (∀ᵐ y ∂ν, f (d y) = y) := by
  obtain ⟨d,md,hd⟩ := h.inverse
  have mp : MeasurePreserving d ν μ := by
    refine ⟨md,?_⟩
    rw [← h.mp.map_eq,Measure.map_map md h.mp.measurable,
      Measure.map_congr (show d ∘ f =ᵐ[μ] id from hd),Measure.map_id]
  have he : ∀ᵐ y ∂ν, f (d y) = y := by
    rw [← h.mp.map_eq]
    apply (ae_map_iff h.mp.measurable.aemeasurable
      (measurableSet_eq_fun (h.mp.measurable.comp md) measurable_id)).mpr
    exact hd.mono fun _ hx => congrArg f hx
  exact ⟨d,⟨mp,f,h.mp.measurable,he⟩,hd,he⟩

end IsoAt
end UniversalPoisson
