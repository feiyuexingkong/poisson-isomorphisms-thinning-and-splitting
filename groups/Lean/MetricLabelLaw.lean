module

public import MetricLabels

@[expose] public section

/-!
# Joint laws of the independently relabeled processes
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
open UniversalPoisson.Codes (unitLaw)
open PoissonGroups.Labels

variable {I : Type*} {w : I → ℝ≥0} {b : ℝ≥0}
  {S : Scene η} {Y : MarkedMap E} {μ : Measure (Config E)}


structure Independent (η : Measure E) (w : I → ℝ≥0) (μ : Measure (Config E))
    (Y : I → MarkedMap E) : Prop where
  marginal : ∀ i, Poisson (η.prod unitLaw) (w i) (μ.map (Y i))
  joint : ∀ (n : ℕ) (f : Fin n → I), Injective f →
    μ.map (fun X i => Y (f i) X) = Measure.pi (fun i => μ.map (Y (f i)))

namespace Painted

variable (h : Painted S Y) (d : Draw (fun i => w i) b) [ProperSpace E] [BorelSpace E]

omit [BorelSpace E] [ProperSpace E] in
lemma pull_union (n : ℕ) (f : Fin n → I) (V : Fin n → Set (E × ℝ)) :
    (fun X i => h.relabel d (f i) X) ⁻¹' univ.pi (fun i => miss (V i)) =
      Y ⁻¹' miss (⋃ i, d.pull (f i) (V i)) := by
  ext X
  rw [mem_preimage,mem_univ_pi]
  change (∀ i, X ∈ h.relabel d (f i) ⁻¹' miss (V i)) ↔ _
  simp_rw [h.act_void]
  simp only [mem_preimage,missing,mem_iUnion]
  grind

variable [IsFiniteMeasureOnCompacts η]


lemma marginal (hμ : Poisson (η.prod unitLaw) b (μ.map Y))
    (hr : 0 < b) (pos : ∀ i, 0 < w i) (i : I) :
    Poisson (η.prod unitLaw) (w i) (μ.map (h.relabel d i)) := by
  have prob := (Measure.isProbabilityMeasure_map_iff h.meas.aemeasurable).mp hμ.prob
  refine poisson_of_void ((Measure.isProbabilityMeasure_map_iff
    (h.colored d i).meas.aemeasurable).mpr prob) ?_
  intro V mv bv
  have fin : (η.prod unitLaw) (d.pull i V) ≠ ∞ := by
    rw [d.volume i mv]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top bv.measure_lt_top.ne
  rw [Measure.map_apply (h.colored d i).meas (measurable_miss mv bv),h.act_void,
    ← Measure.map_apply h.meas (miss_all (d.pull_meas i mv)),
    avoid_finite hμ (d.pull_meas i mv) fin,measureReal_def,d.volume i mv,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_pos (NNReal.coe_pos.mpr (pos i))
      (NNReal.coe_pos.mpr hr)).le,measureReal_def]
  congr 2
  have : (b:ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  field_simp

theorem independent (hμ : Poisson (η.prod unitLaw) b (μ.map Y))
    (hr : 0 < b) (pos : ∀ i, 0 < w i) :
    Independent η w μ (h.relabel d) := by
  refine ⟨h.marginal d hμ hr pos,?_⟩
  intro n f inj
  have prob (i) := (h.marginal d hμ hr pos i).prob
  symm
  refine Measure.pi_eq_generateFrom (C := fun _ => Config.generators (E × ℝ))
    (fun _ => rfl) (fun _ => Config.isPi) ?_ ?_
  · intro i
    exact ⟨fun _ => univ,fun _ => ⟨∅,MeasurableSet.empty,
      isBounded_empty,miss_empty.symm⟩,
      fun _ => measure_lt_top _ _,Set.eq_univ_of_forall fun z => mem_iUnion.mpr ⟨0,mem_univ z⟩⟩
  intro T mt
  change ∀ i, ∃ V, MeasurableSet V ∧ IsBounded V ∧ T i = miss V at mt
  choose V mv bv eq using mt
  let U (i) := d.pull (f i) (V i)
  have mu (i) : MeasurableSet (U i) := d.pull_meas _ (mv i)
  have fin (i) : (η.prod unitLaw) (U i) ≠ ∞ := by
    rw [show U i = d.pull _ _ from rfl,d.volume _ (mv i)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (bv i).measure_lt_top.ne
  have sep : Pairwise (Disjoint on U) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun x hx hy => ne (inj (hx.1.symm.trans hy.1))
  have mf : (η.prod unitLaw) (⋃ i, U i) ≠ ∞ := by
    rw [measure_iUnion sep mu,tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun i _ => fin i
  have q (i) : μ.map (h.relabel d (f i)) (miss (V i)) =
      ENNReal.ofReal (Real.exp (-(b:ℝ) * (η.prod unitLaw).real (U i))) := by
    rw [Measure.map_apply (h.colored d _).meas (measurable_miss (mv _) (bv _)),
      h.act_void,← Measure.map_apply h.meas (miss_all (mu i)),avoid_finite hμ (mu i) (fin i)]
  rw [show T = fun i => miss (V i) from funext eq,
    Measure.map_apply (Measurable.of_eval (fun i => (h.colored d (f i)).meas))
      (MeasurableSet.univ_pi fun i => measurable_miss (mv i) (bv i)),
    h.pull_union d n f V,← Measure.map_apply h.meas (miss_all (MeasurableSet.iUnion mu)),
    avoid_finite hμ (MeasurableSet.iUnion mu) mf,
    measureReal_iUnion_fintype sep mu fin,Finset.mul_sum]
  simp_rw [q]
  have step (s : Finset (Fin n)) :
      ENNReal.ofReal (Real.exp (∑ i ∈ s, -(b:ℝ) * (η.prod unitLaw).real (U i))) =
      ∏ i ∈ s, ENNReal.ofReal (Real.exp (-(b:ℝ) * (η.prod unitLaw).real (U i))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le,ih]
  exact step _

end Painted
end Homogeneous
