module

public import GroupPoisson
public import FiniteMotion

@[expose] public section

/-!
# Conditioning on an empty region outside a block

The outside region can have unbounded closure. Finite Haar measure
suffices. Void probabilities identify the finite-cloud law after
restriction to the outside-void event as an exact scalar multiple.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups
namespace Block

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]
  (B : Block G) (η : Measure G) [η.IsHaarMeasure]
  {μ : Measure (Config G)} {a : ℝ} {W : Set G}

theorem outside_void (hnd : ¬ DiscreteTopology G) (ha : 0 < a)
    (hμ : Config.Poisson η a μ) (x : G) (mw : MeasurableSet W) (fw : η W ≠ ∞)
    (dw : Disjoint (range (B.atPoint x)) W) :
    (μ.restrict (Config.miss W)).map (B.read x) =
      μ (Config.miss W) • process (B.normalized η) (a * η.real B.H) := by
  have := hμ.probability
  have := B.standard
  have := B.countableTopology
  have := B.probability η
  have := B.diffuse η hnd
  have span : ((μ.restrict (Config.miss W)).map (B.read x)).FiniteSpanningSetsIn
      (avoidClass B.H) :=
    ⟨fun _ => univ,fun _ => ⟨∅,MeasurableSet.empty,avoid_empty.symm⟩,
      fun _ => measure_lt_top _ _,Set.eq_univ_of_forall fun z => mem_iUnion.mpr ⟨0,mem_univ z⟩⟩
  apply span.ext avoid_generate avoid_pi
  rintro _ ⟨V,mv,rfl⟩
  have mv' := (B.embedding x).measurableSet_image' mv
  have dv : Disjoint (B.atPoint x '' V) W := dw.mono_left (image_subset_range _ _)
  have fv : η (B.atPoint x '' V) ≠ ∞ :=
    ((measure_mono (image_subset_range _ _)).trans_lt (B.compact_range x).measure_lt_top).ne
  have fu := (measure_union_lt_top fv.lt_top fw.lt_top).ne
  rw [Measure.map_apply (B.read_meas x) (avoid_meas mv),
    Measure.restrict_apply ((B.read_meas x) (avoid_meas mv)),B.read_void,
    ← Config.miss_union,hμ.void_finite (mv'.union mw) fu,measureReal_union dv mw fv fw,
    smul_apply,smul_eq_mul,hμ.void_finite mw fw,
    process_avoid (mul_pos ha (B.volume_pos η)).le mv,B.translate_volume,
    show -a * (η.real B.H * (B.normalized η).real V + η.real W) =
      -a * η.real W + -(a * η.real B.H) * (B.normalized η).real V by ring,
    Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma outside_transfer (hnd : ¬ DiscreteTopology G) (ha : 0 < a)
    (hμ : Config.Poisson η a μ) (x : G) (mw : MeasurableSet W) (fw : η W ≠ ∞)
    (dw : Disjoint (range (B.atPoint x)) W) {p : Cloud B.H → Prop}
    (mp : MeasurableSet {c | p c}) (h : ∀ᵐ X ∂μ, X ∈ Config.miss W → p (B.read x X)) :
    ∀ᵐ c ∂process (B.normalized η) (a * η.real B.H), p c := by
  have pos : μ (Config.miss W) ≠ 0 := by
    rw [hμ.void_finite mw fw]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  apply (Measure.ae_ennreal_smul_measure_iff pos).mp
  rw [← B.outside_void η hnd ha hμ x mw fw dw]
  exact (ae_map_iff (B.read_meas x).aemeasurable mp).mpr
    ((ae_restrict_iff' (Config.miss_all mw)).mpr h)

end Block
end PoissonGroups
