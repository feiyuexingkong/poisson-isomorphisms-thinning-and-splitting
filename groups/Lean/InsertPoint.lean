module

public import PoissonCounts

@[expose] public section

/-!
# Inserting a distinguished point into an empty window

On conditioning there to be exactly one point in a bounded Borel set,
the point is an independent normalized volume sample, and the rest
has the law conditioned on avoidance. We prove the unnormalized measure
identity, which also covers windows of zero volume.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace
open FinitePoissonSplitting
open scoped ENNReal Topology

noncomputable section
namespace PoissonGroups
namespace Config

variable {S : Type*} [TopologicalSpace S] {D U : Set S}

def put (z : S) (X : Config S) : Config S where
  pts := insert z X.pts
  finite K hK := ((X.finite K hK).insert z).subset (by grind)

def insertPoint (p : S × Config S) := put p.1 p.2

lemma insert_void (U : Set S) :
    insertPoint ⁻¹' miss U = Uᶜ ×ˢ miss U := by
  ext p
  simp [insertPoint,put,miss]

lemma count_put {z : S} {X : Config S} (hz : z ∈ D) (hx : X ∈ miss D) :
    (put z X).pts ∩ D = {z} := by
  change insert z X.pts ∩ D = {z}
  change ∀ y ∈ X.pts, y ∉ D at hx
  grind

variable [MeasurableSpace S] {η : Measure S} {μ : Measure (Config S)} {a : ℝ}

lemma measurable_insertPoint : Measurable (insertPoint (S := S)) := by
  apply measurable_generateFrom (s := generators S)
  rintro _ ⟨U,hu,bu,rfl⟩
  rw [insert_void]
  exact hu.compl.prod (miss_meas hu bu)

lemma bounded.ne_top [IsFiniteMeasureOnCompacts η] (bu : bounded U) : η U ≠ ∞ := by
  obtain ⟨K,hK,sub⟩ := bu
  exact ((measure_mono sub).trans_lt hK.measure_lt_top).ne

variable [SecondCountableTopology S] [T1Space S] [BorelSpace S] [StandardBorelSpace S]
  [IsFiniteMeasureOnCompacts η]

lemma Poisson.count_avoid (hm : Poisson η a μ)
    (hd : MeasurableSet D) (bd : bounded D) (hu : MeasurableSet U) (bu : bounded U)
    (sep : Disjoint D U) (k : ℕ) :
    μ (miss U ∩ (count D ⁻¹' {k})) = μ (count D ⁻¹' {k}) * μ (miss U) := by
  have := hm.probability
  let W : Fin 2 → Set S := ![D,U]
  let T : Fin 2 → Set ℕ := ![{k},{0}]
  have hw : ∀ i, MeasurableSet (W i) := Fin.forall_fin_two.mpr ⟨hd,hu⟩
  have bw : ∀ i, bounded (W i) := Fin.forall_fin_two.mpr ⟨bd,bu⟩
  have dw : Pairwise (fun i j => Disjoint (W i) (W j)) := by
    rw [Pairwise,Fin.forall_fin_two]
    constructor <;> rw [Fin.forall_fin_two]
    · exact ⟨fun h => (h rfl).elim,fun _ => sep⟩
    · exact ⟨fun _ => sep.symm,fun h => (h rfl).elim⟩
  have mt (i) : MeasurableSet (T i) := MeasurableSet.of_discrete
  have em : (fun (X : Config S) i => count (W i) X) ⁻¹' univ.pi T =
      miss U ∩ (count D ⁻¹' {k}) := by
    ext X
    rw [miss_count bu]
    simp only [mem_preimage,mem_univ_pi,Fin.forall_fin_two,W,T,Matrix.cons_val_zero,
      Matrix.cons_val_one,mem_inter_iff,mem_singleton_iff,and_comm]
  have mm : Measurable (fun (X : Config S) i => count (W i) X) :=
    Measurable.of_eval fun i => measurable_count (hw i) (bw i)
  rw [← em,← Measure.map_apply mm (MeasurableSet.univ_pi mt),
    hm.independent_counts 2 W hw bw dw,Measure.pi_pi,Fin.prod_univ_two,
    Measure.map_apply (measurable_count (hw 0) (bw 0)) (mt 0),
    Measure.map_apply (measurable_count (hw 1) (bw 1)) (mt 1),miss_count bu]
  rfl

variable [NullSingletonClass η]

lemma Poisson.one_count (hm : Poisson η a μ) (ha : 0 ≤ a)
    (hd : MeasurableSet D) (bd : bounded D) :
    μ (count D ⁻¹' {1}) = ENNReal.ofReal a * η D * μ (miss D) := by
  rw [hm.count_law ha D hd bd 1,expTerm_one,hm.void _ hd bd,neg_mul,
    ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_mul ha,measureReal_def,
    ENNReal.ofReal_toReal bd.ne_top,mul_comm]

theorem Poisson.single_insert (hm : Poisson η a μ) (ha : 0 ≤ a)
    (hd : MeasurableSet D) (bd : bounded D) :
    ENNReal.ofReal a • (((η.restrict D).prod (μ.restrict (miss D))).map insertPoint) =
      μ.restrict (count D ⁻¹' {1}) := by
  have := hm.probability
  symm
  have span : (μ.restrict (count D ⁻¹' {1})).FiniteSpanningSetsIn (generators S) :=
    ⟨fun _ => univ,fun _ => ⟨∅,MeasurableSet.empty,⟨∅,isCompact_empty,Subset.rfl⟩,miss_empty.symm⟩,
      fun _ => measure_lt_top _ _,Set.eq_univ_of_forall fun x => mem_iUnion.mpr ⟨0,mem_univ x⟩⟩
  apply span.ext rfl generators_pi
  rintro _ ⟨U,hu,bu,rfl⟩
  have h := miss_meas hu bu
  have be : bounded (D \ U) := bd.mono sdiff_subset
  have me := hd.diff hu
  have eq : miss U ∩ (count D ⁻¹' {1}) = miss U ∩ (count (D \ U) ⁻¹' {1}) := by
    ext X
    by_cases hX : X ∈ miss U
    · have e : X.pts ∩ D = X.pts ∩ (D \ U) := by
        change ∀ y ∈ X.pts, y ∉ U at hX
        grind
      simp [hX,count,e]
    simp [hX]
  have p := hm.count_avoid me be hu bu disjoint_sdiff_left 0
  rw [← miss_count be,← miss_union,union_comm,sdiff_union_self] at p
  rw [Measure.restrict_apply h,eq,hm.count_avoid me be hu bu disjoint_sdiff_left 1,
    hm.one_count ha me be,smul_apply,smul_eq_mul,Measure.map_apply measurable_insertPoint h,
    insert_void,Measure.prod_prod,Measure.restrict_apply hu.compl,Measure.restrict_apply h,
    inter_comm Uᶜ,← sdiff_eq,← miss_union,union_comm U D,p,mul_assoc,mul_assoc]

end Config
end PoissonGroups
