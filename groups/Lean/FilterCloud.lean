module

public import ScoreTest
public import LabelLaw

@[expose] public section

/-!
# Changing labels and refreshing the marks on a finite cloud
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
  {A B : Set E} {C D : Set (Config E)}


open UniversalPoisson.Codes (unitLaw)
open PoissonGroups (avoid avoid_meas process_avoid avoidClass avoid_generate avoid_pi)
open PoissonGroups.Labels (Draw)

variable {I : Type*} {w : I → ℝ} {v : ℝ} (d : Draw w v) (i : I)

open scoped Classical in
def filterCloud (c : Cloud (E × ℝ)) : Cloud (E × ℝ) :=
  ⟨(c.pts.filter fun z => d.label z.2 = i).image (Prod.map id d.mark)⟩

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [MetricSpace E] in
lemma filter_avoid (U : Set (E × ℝ)) : filterCloud d i ⁻¹' avoid U = avoid (d.pull i U) := by
  classical
  ext c
  simp only [mem_preimage,filterCloud,avoid,mem_ofPred_eq,Finset.mem_image,
    Finset.mem_filter,PoissonGroups.Labels.Draw.pull]
  grind

lemma filter_meas : Measurable (filterCloud (E := E) d i) := by
  have h : @Measurable _ _ _ (generateFrom (avoidClass (E × ℝ))) (filterCloud d i) := by
    apply measurable_generateFrom
    rintro _ ⟨V,m,rfl⟩
    rw [filter_avoid]
    exact avoid_meas (d.pull_meas i m)
  rwa [← avoid_generate] at h

variable {ν : Measure E} [IsProbabilityMeasure ν] [NullSingletonClass ν]

omit [BorelSpace E] [ProperSpace E] [MetricSpace E] in
lemma label_volume {U : Set (E × ℝ)} (m : MeasurableSet U)
    (hv : 0 < v) (hw : 0 < w i) :
    v * (η.prod unitLaw).real (d.pull i U) =
    w i * (η.prod unitLaw).real U := by
  rw [measureReal_def,d.volume i m,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_pos hw hv).le,measureReal_def]
  field_simp

theorem filter_mp (ν : Measure E) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hv : 0 < v) (hw : 0 < w i) {s : ℝ} (hs : 0 ≤ s) :
    MeasurePreserving (filterCloud d i) (process (ν.prod unitLaw) (v*s))
      (process (ν.prod unitLaw) (w i*s)) := by
  have m := filter_meas (E := E) d i
  have := process_probability (ν.prod unitLaw) (mul_nonneg hw.le hs)
  have span : (process (ν.prod unitLaw) (w i*s)).FiniteSpanningSetsIn (avoidClass (E × ℝ)) :=
    ⟨fun _ => univ,fun _ => ⟨∅,MeasurableSet.empty,PoissonGroups.avoid_empty.symm⟩,
      fun _ => measure_lt_top _ _,Set.eq_univ_of_forall fun x => mem_iUnion.mpr ⟨0,mem_univ x⟩⟩
  refine ⟨m,(span.ext avoid_generate avoid_pi ?_).symm⟩
  rintro _ ⟨V,mv,rfl⟩
  rw [Measure.map_apply m (avoid_meas mv),filter_avoid,
    process_avoid (mul_nonneg hv.le hs) (d.pull_meas i mv),
    process_avoid (mul_nonneg hw.le hs) mv]
  have h := label_volume (η := ν) d i mv hv hw
  congr 2
  linarith [congrArg (s * ·) h]

end Homogeneous
