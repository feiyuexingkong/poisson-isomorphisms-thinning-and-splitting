module

public import ActionOnSets
public import PoissonWindows
public import PoissonCounts

@[expose] public section

/-!
# Poisson observations in moving frames

Use the metric configuration space with its avoidance sigma-field.
The observation of a deterministic set in the coordinates of an
invariant isometry has the corresponding finite-cloud Poisson law.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [ProperSpace E]
variable {η : Measure E} {a : ℝ≥0} {μ : Measure (Config E)}
    {K : Set E}

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
lemma miss_image (g : E ≃ᵢ E) (K : Set E) :
    carry g ⁻¹' miss K = miss (g ⁻¹' K) := by
  ext X
  simp only [mem_preimage,in_miss,carry,eq_empty_iff_forall_notMem,
    mem_inter_iff,not_and]
  constructor
  · exact fun h z hz => h _ ⟨z,hz,rfl⟩
  rintro h _ ⟨z,hz,rfl⟩
  exact h _ hz

lemma carry_preserving (P : Poisson η a μ) (g : E ≃ᵢ E)
    (mp : MeasurePreserving g η η) : MeasurePreserving (carry g) μ μ := by
  have m : Measurable (carry g) :=
    carry_meas (g := fun _ => g) (mp.measurable.comp measurable_snd) measurable_id
  have := P.prob
  refine ⟨m,law_ext ?_⟩
  intro K mk bk
  rw [Measure.map_apply m (measurable_miss mk bk),miss_image,
    P.avoid (mk.preimage mp.measurable) (isometry_preimage _ bk),
    mp.measureReal_preimage mk.nullMeasurableSet,P.avoid mk bk]

abbrev onSet (η : Measure E) (K : Set E) := PoissonGroups.Config.inside η K

lemma cloud_law [NullSingletonClass η] (P : Poisson η a μ)
    (mk : MeasurableSet K) (bk : IsBounded K) (hp : η K ≠ 0) :
    MeasurePreserving (cloud K bk) μ (process (onSet η K) (a * η.real K)) := by
  have hf := P.finite K bk
  have := PoissonGroups.Config.inside_probability hp hf
  have p : 0 ≤ (a : ℝ) * η.real K := mul_nonneg a.coe_nonneg measureReal_nonneg
  have := process_probability (onSet η K) p
  have span : (process (onSet η K) (a * η.real K)).FiniteSpanningSetsIn
      (PoissonGroups.avoidClass E) :=
    ⟨fun _ => univ,fun _ => ⟨∅,MeasurableSet.empty,PoissonGroups.avoid_empty.symm⟩,
      fun _ => measure_lt_top _ _,Set.eq_univ_of_forall fun x => mem_iUnion.mpr ⟨0,mem_univ x⟩⟩
  refine ⟨measurable_cloud mk bk,(span.ext PoissonGroups.avoid_generate
    PoissonGroups.avoid_pi ?_).symm⟩
  rintro _ ⟨V,mv,rfl⟩
  have e : cloud K bk ⁻¹' PoissonGroups.avoid V = miss (K ∩ V) := by
    ext X
    simp only [mem_preimage,PoissonGroups.avoid,mem_ofPred_eq,mem_cloud,in_miss,
      eq_empty_iff_forall_notMem,mem_inter_iff]
    grind
  rw [Measure.map_apply (measurable_cloud mk bk) (PoissonGroups.avoid_meas mv),e,
    P.avoid (mk.inter mv) (bk.subset inter_subset_left),
    PoissonGroups.process_avoid p mv,PoissonGroups.Config.volume hp hf mv,
    neg_mul,neg_mul,mul_assoc]

def inChart (K : Set E) (bk : IsBounded K) (g : E ≃ᵢ E) :=
  cloud K bk ∘ carry g.symm

lemma inChart_meas {T : Type*} [MeasurableSpace T] {g : T → E ≃ᵢ E} {X : T → Config E}
    (mk : MeasurableSet K) (bk : IsBounded K)
    (mg : Measurable (fun p : T × E => (g p.1).symm p.2)) (mx : Measurable X) :
    Measurable (fun t => inChart K bk (g t) (X t)) :=
  (measurable_cloud mk bk).comp (carry_meas mg mx)

lemma inChart_law [NullSingletonClass η] (P : Poisson η a μ)
    (mk : MeasurableSet K) (bk : IsBounded K) (hp : η K ≠ 0)
    (g : E ≃ᵢ E) (mp : MeasurePreserving g.symm η η) :
    MeasurePreserving (inChart K bk g) μ (process (onSet η K) (a * η.real K)) :=
  (cloud_law P mk bk hp).comp (carry_preserving P _ mp)

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
lemma read_chart (bk : IsBounded K) (g : E ≃ᵢ E) (X : Config E) (z : E) :
    z ∈ (inChart K bk g X).pts ↔ g z ∈ X.pts ∧ z ∈ K := by
  rw [inChart,comp_apply,mem_cloud]
  have h := carry_mem g.symm X (g z)
  rw [IsometryEquiv.symm_apply_apply] at h
  rw [h]

end Homogeneous
