module

public import DisjointCodes
public import KeepBase
public import Mathlib.Probability.Kernel.Composition.Prod

@[expose] public section

/-!
# Packing a local observation and a real seed without loss

The code takes just the law of the observation as its parameter. In
particular the frame in world coordinates never enters the choice of
a cumulative distribution function.
-/
open MeasureTheory Set Function Filter ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
noncomputable section
namespace UniversalPoisson.Codes

abbrev LawsOf (Z : Type*) [MeasurableSpace Z] :=
  {ρ : Measure Z // IsProbabilityMeasure ρ}

variable {X T Z : Type*} [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace Z]

def probabilityKernel (Z : Type*) [MeasurableSpace Z] : Kernel (LawsOf Z) Z :=
  ⟨Subtype.val,measurable_subtypeVal⟩

instance : IsMarkovKernel (probabilityKernel Z) :=
  ⟨fun ρ => ρ.property⟩

def paddedKernel (Z : Type*) [MeasurableSpace Z] : Kernel (LawsOf Z) (Z × ℝ) :=
  probabilityKernel Z ×ₖ Kernel.const _ unitLaw

instance : IsMarkovKernel (paddedKernel Z) := by unfold paddedKernel; infer_instance

theorem padded_eq (ρ : LawsOf Z) :
    paddedKernel Z ρ = ρ.val.prod unitLaw := by
  rw [paddedKernel,Kernel.prod_apply]
  rfl

instance (ρ : LawsOf Z) : NullSingletonClass (paddedKernel Z ρ) := by
  rw [padded_eq]
  constructor
  intro x
  apply measure_mono_null (t := (univ : Set Z) ×ˢ {x.2})
  · exact singleton_subset_iff.mpr ⟨trivial,rfl⟩
  · rw [Measure.prod_prod,measure_singleton,mul_zero]

variable (μ : Measure X) [IsProbabilityMeasure μ] (v : T → X → Z)
    (mv : Measurable (uncurry v))

def shape (μ : Measure X) [IsProbabilityMeasure μ] {v : T → X → Z}
    (mv : Measurable (uncurry v)) (t : T) : LawsOf Z :=
  ⟨μ.map (v t),⟨by
    have m : Measurable (v t) := mv.comp measurable_prodMk_left
    rw [Measure.map_apply m MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩

theorem shape_meas : Measurable (shape μ mv) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro B mb
  have m (t : T) : Measurable (v t) := mv.comp measurable_prodMk_left
  simp only [Measure.map_apply (m _) mb]
  exact measurable_measure_prodMk_left (mb.preimage mv)

variable [StandardBorelSpace Z] [Nonempty Z]

def packed (Z : Type*) [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] :=
  kernelCode (paddedKernel Z)

def put (μ : Measure X) [IsProbabilityMeasure μ] {v : T → X → Z}
    (mv : Measurable (uncurry v)) (t : T) (x : X × ℝ) :=
  (packed Z).encode (shape μ mv t) (v t x.1,x.2)

theorem put_meas : Measurable (uncurry (put μ mv)) := by
  exact (packed Z).me.comp (((shape_meas μ v mv).comp measurable_fst).prodMk
    ((mv.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd))

omit [StandardBorelSpace Z] [Nonempty Z] in
theorem observation_law (t : T) :
    MeasurePreserving (Prod.map (v t) id) (μ.prod unitLaw) (paddedKernel Z (shape μ mv t)) := by
  have m : Measurable (v t) := mv.comp measurable_prodMk_left
  refine ⟨m.prodMap measurable_id,?_⟩
  rw [← Measure.map_prod_map μ unitLaw m measurable_id,Measure.map_id,padded_eq]
  rfl

theorem put_law (t : T) : (μ.prod unitLaw).map (put μ mv t) = unitLaw := by
  have p := observation_law μ v mv t
  change (μ.prod unitLaw).map ((packed Z).encode (shape μ mv t) ∘ Prod.map (v t) id) = _
  rw [← Measure.map_map ((packed Z).encode_meas _) p.measurable,p.map_eq,Code.uniform]

theorem put_back (t : T) :
    ∀ᵐ x ∂μ.prod unitLaw,
      (packed Z).sample (shape μ mv t) (put μ mv t x) = (v t x.1,x.2) :=
  (observation_law μ v mv t).quasiMeasurePreserving.ae ((packed Z).value _)

end UniversalPoisson.Codes
