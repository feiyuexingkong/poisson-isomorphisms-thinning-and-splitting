module

public import FiniteMotion
public import MarkedObservation

@[expose] public section

/-!
# Poisson restrictions in Borel sets of finite measure without boundedness
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open FinitePoissonSplitting UniversalPoisson.Codes
open scoped ENNReal Topology

noncomputable section
namespace PoissonGroups

variable {S : Type*} [TopologicalSpace S] {K : Set S}

namespace Config

open scoped Classical in
def finiteWindow (K : Set S) (X : Config S) : Cloud S :=
  if h : (X.pts ∩ K).Finite then ⟨h.toFinset⟩ else ∅

lemma mem_finiteWindow {X : Config S} (h : (X.pts ∩ K).Finite) (z : S) :
    z ∈ (finiteWindow K X).pts ↔ z ∈ X.pts ∧ z ∈ K := by
  classical
  simp [finiteWindow,h]

variable [SigmaCompactSpace S]

private lemma fit (h : K.Finite) : ∃ n, K ⊆ compactCovering S n := by
  induction K, h using Set.Finite.induction_on with
  | empty => exact ⟨0,empty_subset _⟩
  | @insert x T _ _ ih =>
    obtain ⟨m,hm⟩ := exists_mem_compactCovering x
    obtain ⟨n,hn⟩ := ih
    exact ⟨max m n,insert_subset (compactCovering_subset S (le_max_left _ _) hm)
      (hn.trans (compactCovering_subset S (le_max_right _ _)))⟩

lemma finite_event (K : Set S) : {X : Config S | (X.pts ∩ K).Finite} =
    ⋃ n : ℕ, miss (K \ compactCovering S n) := by
  ext X
  rw [mem_iUnion]
  constructor
  · intro h
    obtain ⟨n,hn⟩ := fit h
    exact ⟨n,fun z hz q => q.2 (hn ⟨hz,q.1⟩)⟩
  rintro ⟨n,hn⟩
  exact (X.finite _ (isCompact_compactCovering S n)).subset
    (fun z hz => ⟨hz.1,Classical.byContradiction fun q => hn z hz.1 ⟨hz.2,q⟩⟩)

variable [MeasurableSpace S] [T2Space S] [BorelSpace S]
    {η : Measure S} {a : ℝ} {μ : Measure (Config S)}

lemma finite_event_meas (m : MeasurableSet K) :
    MeasurableSet {X : Config S | (X.pts ∩ K).Finite} := by
  rw [finite_event K]
  exact MeasurableSet.iUnion fun n =>
    miss_all (m.diff (isCompact_compactCovering S n).measurableSet)

lemma Poisson.finite_window (h : Poisson η a μ) (m : MeasurableSet K) (f : η K ≠ ∞) :
    ∀ᵐ X ∂μ, (X.pts ∩ K).Finite := by
  have := h.probability
  let L (n : ℕ) := K \ compactCovering S n
  have me (n) : MeasurableSet (L n) := m.diff (isCompact_compactCovering S n).measurableSet
  have fi (n) : η (L n) ≠ ∞ := ne_top_of_le_ne_top f (measure_mono sdiff_subset)
  have anti : Antitone L := fun i j hij z hz =>
    ⟨hz.1,fun hz' => hz.2 (compactCovering_subset S hij hz')⟩
  have mono : Monotone (miss ∘ L) := fun i j hij X hX z hz hz' => hX z hz (anti hij hz')
  have eq : ⋂ n, L n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨n,hn⟩ := exists_mem_compactCovering z
    exact (mem_iInter.mp hz n).2 hn
  have l := tendsto_measure_iInter_atTop (μ := η)
    (fun n => (me n).nullMeasurableSet) anti ⟨0,fi 0⟩
  rw [eq,measure_empty] at l
  have t := ENNReal.tendsto_ofReal
    (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds (x := -a) |>.mul ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp l)))
  simp only [ENNReal.toReal_zero,mul_zero,Real.exp_zero,ENNReal.ofReal_one] at t
  apply ae_iff.mpr
  apply (prob_compl_eq_zero_iff (finite_event_meas m)).mpr
  rw [finite_event K]
  exact tendsto_nhds_unique (tendsto_measure_iUnion_atTop (μ := μ) mono)
    (t.congr (fun n => (h.void_finite (me n) (fi n)).symm))

variable [SecondCountableTopology S] [StandardBorelSpace S]

lemma finiteWindow_meas (m : MeasurableSet K) : Measurable (finiteWindow K) := by
  refine Eq.mpr (congrArg (fun σ : MeasurableSpace (Cloud S) =>
    @Measurable _ _ inferInstance σ (finiteWindow K)) (avoid_generate (S := S))) ?_
  apply measurable_generateFrom (s := avoidClass S)
  rintro _ ⟨V,mv,rfl⟩
  have e : finiteWindow K ⁻¹' avoid V = miss (K ∩ V) ∪
      {X : Config S | (X.pts ∩ K).Finite}ᶜ := by
    ext X
    by_cases h : (X.pts ∩ K).Finite
    · simp only [mem_preimage,avoid,miss,mem_ofPred_eq,mem_finiteWindow h,mem_inter_iff,
        mem_union,mem_compl_iff,h,not_true_eq_false,or_false]
      grind
    simp [finiteWindow,h,avoid]
  rw [e]
  exact (miss_all (m.inter mv)).union (finite_event_meas m).compl

lemma Poisson.restriction_finite [NullSingletonClass η] (h : Poisson η a μ)
    (ha : 0 ≤ a) (m : MeasurableSet K) (p : η K ≠ 0) (f : η K ≠ ∞) :
    MeasurePreserving (finiteWindow K) μ (process (inside η K) (a * η.real K)) := by
  have := inside_probability p f
  have he : 0 ≤ a * η.real K := mul_nonneg ha measureReal_nonneg
  have := process_probability (inside η K) he
  have span : (process (inside η K) (a * η.real K)).FiniteSpanningSetsIn (avoidClass S) :=
    ⟨fun _ => univ,fun _ => ⟨∅,MeasurableSet.empty,avoid_empty.symm⟩,
      fun _ => measure_lt_top _ _,Set.eq_univ_of_forall fun x => mem_iUnion.mpr ⟨0,mem_univ x⟩⟩
  refine ⟨finiteWindow_meas m,?_⟩
  symm
  apply span.ext avoid_generate avoid_pi
  rintro _ ⟨V,hv,rfl⟩
  have ae : finiteWindow K ⁻¹' avoid V =ᵐ[μ] miss (K ∩ V) := by
    filter_upwards [h.finite_window m f] with X hx
    simp only [mem_preimage,avoid,miss,mem_ofPred_eq,mem_finiteWindow hx,mem_inter_iff]
    grind
  rw [Measure.map_apply (finiteWindow_meas m) (avoid_meas hv),measure_congr ae,
    h.void_finite (m.inter hv) (ne_top_of_le_ne_top f (measure_mono inter_subset_left)),
    process_avoid he hv,volume p f hv,show -(a * η.real K) * (inside η K).real V =
      -a * (η.real K * (inside η K).real V) by ring]

end Config
end PoissonGroups
