module

public import CodeQuantile
public import Mathlib.Probability.Kernel.Composition.MapComap

-- Source: 同一映射的泊松同构/Lean/KernelCode.lean. Only local import names changed.
@[expose] public section

/-!
# Jointly measurable lossless codes for atomless probability kernels

The parameter need not have a topology or a probability distribution.
All joint measurability assertions refer to the original sigma algebras.
-/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped ENNReal Topology

noncomputable section
namespace UniversalPoisson
namespace Codes
variable {T A : Type*} [MeasurableSpace T] [MeasurableSpace A]

/-- An invertible sampler. The inverse recovers even its input seed. -/
structure Code (T A : Type*) [MeasurableSpace T] [MeasurableSpace A]
    (K : T → Measure A) where
  sample : T → ℝ → A
  encode : T → A → ℝ
  ms : Measurable (uncurry sample)
  me : Measurable (uncurry encode)
  law : ∀ t, unitLaw.map (sample t) = K t
  seed : ∀ t, ∀ᵐ u ∂unitLaw, encode t (sample t u) = u

namespace Code
variable {K : T → Measure A} (c : Code T A K)
theorem sample_meas (t : T) : Measurable (c.sample t) :=
  c.ms.comp (measurable_const.prodMk measurable_id)

theorem encode_meas (t : T) : Measurable (c.encode t) :=
  c.me.comp (measurable_const.prodMk measurable_id)

theorem uniform (t : T) : (K t).map (c.encode t) = unitLaw := by
  have hs : c.encode t ∘ c.sample t =ᵐ[unitLaw] id := c.seed t
  rw [← c.law t, Measure.map_map (c.encode_meas t) (c.sample_meas t),
    Measure.map_congr hs, Measure.map_id]

theorem value [MeasurableEq A] (t : T) :
    ∀ᵐ x ∂K t, c.sample t (c.encode t x) = x := by
  rw [← c.law t]
  apply (ae_map_iff (c.sample_meas t).aemeasurable
    (measurableSet_eq_fun ((c.sample_meas t).comp (c.encode_meas t)) measurable_id)).mpr
  exact (c.seed t).mono (fun _ h => congrArg (c.sample t) h)
end Code


/-- An embedding preserves the absence of atoms. -/
theorem diffuse_embedding (μ : Measure A) [NullSingletonClass μ]
    {e : A → ℝ} (he : MeasurableEmbedding e) :
    NullSingletonClass (μ.map e) := by
  constructor
  intro x
  rw [he.map_apply]
  apply Set.Subsingleton.measure_zero
  exact Set.subsingleton_singleton.preimage he.injective


variable [StandardBorelSpace A] [Nonempty A]

/-- Parametrized, invertible probability integral transform on any
standard Borel output space with atomless conditional laws. -/
def kernelCode (K : Kernel T A) [IsMarkovKernel K]
    [∀ t, NullSingletonClass (K t)] : Code T A (fun t => K t) := by
  let e := embeddingReal A
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal A
  let L := K.map e
  have hl (t : T) : L t = (K t).map e := Kernel.map_apply K he.measurable t
  have : IsMarkovKernel L := by
    constructor
    intro a
    rw [hl]
    constructor
    rw [Measure.map_apply he.measurable MeasurableSet.univ,preimage_univ,measure_univ]
  have : ∀ t, NullSingletonClass (L t) := fun t => by
    rw [hl]
    exact diffuse_embedding (K t) he
  let f := fun t u => he.invFun (quantile (L t) u)
  let g := fun t x => cdf (L t) (e x)
  refine ⟨f,g, he.measurable_invFun.comp (quantile_joint L),
    (cdf_joint L).comp (measurable_fst.prodMk (he.measurable.comp measurable_snd)), ?_, ?_⟩
  · intro t
    have mq : Measurable (quantile (L t)) :=
      (quantile_joint L).comp (measurable_const.prodMk measurable_id)
    change unitLaw.map (he.invFun ∘ quantile (L t)) = K t
    rw [← Measure.map_map he.measurable_invFun mq, quantile_law L t, hl t,
      Measure.map_map he.measurable_invFun he.measurable,he.leftInverse_invFun.id,Measure.map_id]
  · intro t
    have mq : Measurable (quantile (L t)) :=
      (quantile_joint L).comp (measurable_const.prodMk measurable_id)
    have hr : ∀ᵐ y ∂unitLaw.map (quantile (L t)), e (he.invFun y) = y := by
      rw [quantile_law L t, hl, he.ae_map_iff]
      exact Eventually.of_forall fun x => congrArg e (he.leftInverse_invFun x)
    filter_upwards [unit_seed,ae_of_ae_map mq.aemeasurable hr] with u hu hv
    change cdf (L t) (e (he.invFun (quantile (L t) u))) = u
    rw [hv]
    exact (quantile_facts (L t) hu).1

end Codes
end UniversalPoisson
