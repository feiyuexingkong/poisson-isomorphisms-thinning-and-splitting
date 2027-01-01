module

public import CountWindows

@[expose] public section

/-!
# Equivalence with independent Poisson counts

The void-law definition used for group splittings is equivalent to the
usual definition on locally finite simple configurations. In fact the
complete restrictions to disjoint bounded Borel windows are independent.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open FinitePoissonSplitting
open scoped ENNReal Topology

noncomputable section
namespace PoissonGroups

variable {S : Type*} [MeasurableSpace S]

lemma process_card (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    [MeasurableEq S] (a : ℝ) (k : ℕ) :
    process ν a (Cloud.card ⁻¹' {k}) = ENNReal.ofReal (Real.exp (-a) * expTerm a k) := by
  have me := measurable_card (S := S) (measurableSet_singleton k)
  have he (n : ℕ) :
      ((iid ν n).map sample) (Cloud.card ⁻¹' {k}) = if n=k then 1 else 0 := by
    rw [Measure.map_apply measurable_sample me]
    split
    · next h =>
      have e : sample ⁻¹' (Cloud.card ⁻¹' {k}) =ᵐ[iid ν n] univ := by
        filter_upwards [ae_injective ν n] with x hx
        simp [card_sample hx,h]
      rw [measure_congr e,measure_univ]
    · next h =>
      have e : sample ⁻¹' (Cloud.card ⁻¹' {k}) =ᵐ[iid ν n] ∅ := by
        filter_upwards [ae_injective ν n] with x hx
        simp [card_sample hx,h]
      rw [measure_congr e,measure_empty]
  rw [process,Measure.sum_apply _ me,tsum_eq_single k]
  · rw [smul_apply,smul_eq_mul,he,ite_eq_left rfl,mul_one]
  · intro n hn
    rw [smul_apply,smul_eq_mul,he,ite_eq_right hn,mul_zero]

namespace Config

variable [TopologicalSpace S] {η : Measure S} {μ : Measure (Config S)} {a : ℝ}

def CountLaw (η : Measure S) (a : ℝ) (μ : Measure (Config S)) :=
  ∀ U : Set S, MeasurableSet U → bounded U → ∀ k : ℕ,
    μ (count U ⁻¹' {k}) =
      ENNReal.ofReal (Real.exp (-(a * η.real U)) * expTerm (a * η.real U) k)

def IndependentCounts (μ : Measure (Config S)) :=
  ∀ (n : ℕ) (U : Fin n → Set S), (∀ i, MeasurableSet (U i)) → (∀ i, bounded (U i)) →
    Pairwise (fun i j => Disjoint (U i) (U j)) →
    μ.map (fun X i => count (U i) X) = Measure.pi (fun i => μ.map (count (U i)))

theorem CountLaw.poisson (h : CountLaw η a μ) (hp : IsProbabilityMeasure μ) :
    Poisson η a μ := by
  refine ⟨hp,?_⟩
  intro U hu bu
  rw [miss_count bu,h U hu bu 0,expTerm_zero,mul_one,neg_mul]

variable [SecondCountableTopology S] [T1Space S] [BorelSpace S] [StandardBorelSpace S]
  [IsFiniteMeasureOnCompacts η]

lemma Poisson.count_law [NullSingletonClass η] (hm : Poisson η a μ)
    (ha : 0 ≤ a) : CountLaw η a μ := by
  intro U hu bu k
  have hp := hm.probability
  by_cases hs : η U = 0
  · have full : μ (count U ⁻¹' {0}) = 1 := by
      rw [← miss_count bu,hm.void U hu bu]
      simp [measureReal_def,hs]
    by_cases hk : k = 0
    · rw [hk,full]
      simp [measureReal_def,hs]
    have hz := (prob_compl_eq_zero_iff
      ((measurable_count hu bu) (measurableSet_singleton 0))).mpr full
    have h0 : μ (count U ⁻¹' {k}) = 0 := by
      refine measure_mono_null ?_ hz
      intro X hx hx'
      exact hk (hx.symm.trans hx')
    simp [h0,expTerm,measureReal_def,hs,zero_pow hk]
  have hf : η U ≠ ∞ := by
    obtain ⟨K,hk,sub⟩ := bu
    exact ((measure_mono sub).trans_lt hk.measure_lt_top).ne
  have := inside_probability hs hf
  rw [cut_count bu,preimage_comp,← Measure.map_apply (measurable_cut hu bu)
    (measurable_card (measurableSet_singleton _)),hm.restriction ha hu bu hs hf,process_card]


lemma Poisson.independent_cuts (hm : Poisson η a μ)
    {n : ℕ} (U : Fin n → Set S) (hu : ∀ i, MeasurableSet (U i))
    (bu : ∀ i, bounded (U i)) (sep : Pairwise (fun i j => Disjoint (U i) (U j))) :
    μ.map (fun X i => cut (bu i) X) = Measure.pi (fun i => μ.map (cut (bu i))) := by
  have := hm.probability
  have mp (i) : IsProbabilityMeasure (μ.map (cut (bu i))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_cut (hu i) (bu i)).aemeasurable).mpr
      hm.probability
  symm
  refine Measure.pi_eq_generateFrom (C := fun _ => avoidClass S)
    (fun _ => avoid_generate.symm) (fun _ => avoid_pi) ?_ ?_
  · intro i
    exact ⟨fun _ => univ,fun _ => ⟨∅,MeasurableSet.empty,avoid_empty.symm⟩,
      fun _ => measure_lt_top _ _,Set.eq_univ_of_forall fun x => mem_iUnion.mpr ⟨0,mem_univ x⟩⟩
  intro T hT
  change ∀ i, ∃ V : Set S, MeasurableSet V ∧ T i = avoid V at hT
  choose V hV he using hT
  let W (i) := U i ∩ V i
  have hw (i) : MeasurableSet (W i) := (hu i).inter (hV i)
  have bw (i) : bounded (W i) := (bu i).mono inter_subset_left
  have dw : Pairwise (fun i j => Disjoint (W i) (W j)) :=
    fun _ _ hij => (sep hij).mono inter_subset_left inter_subset_left
  have union : bounded (⋃ i, W i) := by
    choose K hk sub using (show ∀ i, ∃ K, IsCompact K ∧ W i ⊆ K from bw)
    exact ⟨_,isCompact_iUnion hk,iUnion_mono sub⟩
  have fin (i) : η (W i) ≠ ∞ := by
    obtain ⟨K,hk,sub⟩ := bw i
    exact ((measure_mono sub).trans_lt hk.measure_lt_top).ne
  have eq : (fun (X : Config S) i => cut (bu i) X) ⁻¹' univ.pi T = miss (⋃ i, W i) := by
    ext X
    rw [show T = fun i => avoid (V i) from funext he]
    simp only [mem_preimage,mem_univ_pi,avoid,miss,mem_ofPred_eq,mem_cut,mem_iUnion,W,
      mem_inter_iff]
    grind
  have q (i) : μ.map (cut (bu i)) (T i) =
      ENNReal.ofReal (Real.exp (-a * η.real (W i))) := by
    rw [he i,Measure.map_apply (measurable_cut (hu i) (bu i)) (avoid_meas (hV i)),cut_void]
    exact hm.void _ (hw i) (bw i)
  have me : Measurable (fun (X : Config S) i => cut (bu i) X) :=
    Measurable.of_eval fun i => measurable_cut (hu i) (bu i)
  rw [Measure.map_apply me (MeasurableSet.univ_pi fun i => by rw [he i]; exact avoid_meas (hV i)),
    eq,hm.void _ (MeasurableSet.iUnion hw) union,measureReal_iUnion_fintype dw hw fin,Finset.mul_sum]
  simp_rw [q]
  have step (s : Finset (Fin n)) :
      ENNReal.ofReal (Real.exp (∑ i ∈ s, -a * η.real (W i))) =
      ∏ i ∈ s, ENNReal.ofReal (Real.exp (-a * η.real (W i))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le,ih]
  exact step _

lemma Poisson.independent_counts (hm : Poisson η a μ) : IndependentCounts μ := by
  intro n U hu bu sep
  have := hm.probability
  have mp (i) : MeasurePreserving Cloud.card (μ.map (cut (bu i))) (μ.map (count (U i))) :=
    ⟨measurable_card,by rw [Measure.map_map measurable_card (measurable_cut (hu i) (bu i)),
      cut_count (bu i)]⟩
  have prob (i) : IsProbabilityMeasure (μ.map (count (U i))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_count (hu i) (bu i)).aemeasurable).mpr
      hm.probability
  have law := measurePreserving_pi (fun i => μ.map (cut (bu i))) (fun i => μ.map (count (U i)))
    (f := fun _ => Cloud.card) mp
  have eq : (fun (X : Config S) i => count (U i) X) =
      (fun (Y : Fin n → Cloud S) i => (Y i).card) ∘ (fun X i => cut (bu i) X) := by
    funext X i
    exact congrFun (cut_count (bu i)) X
  rw [eq,← Measure.map_map law.measurable
    (Measurable.of_eval fun i => measurable_cut (hu i) (bu i)),
    hm.independent_cuts U hu bu sep,law.map_eq]

/-- Equivalence to the definition by independent counts in disjoint windows. -/
theorem poisson_iff_counts [NullSingletonClass η] (ha : 0 ≤ a) :
    Poisson η a μ ↔ IsProbabilityMeasure μ ∧ CountLaw η a μ ∧ IndependentCounts μ :=
  ⟨fun h => ⟨h.probability,h.count_law ha,h.independent_counts⟩,
    fun h => h.2.1.poisson h.1⟩

end Config
end PoissonGroups
