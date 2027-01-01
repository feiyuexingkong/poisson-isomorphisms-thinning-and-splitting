module

public import LabelAction

@[expose] public section

/-!
# Independent marked Poisson processes within each class of labels

For any finite list of distinct labels, the entire configuration laws
factor. Products of avoidance events form the determining family. The
preimages of the windows are disjoint solely by distinctness of labels.
-/

open MeasureTheory Set Filter Function TopologicalSpace
open UniversalPoisson.Codes
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Labels

variable {I : Type*} {w : I → ℝ} {r : ℝ}
    {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

structure Independent (η : Measure G) (w : I → ℝ) (μ : Measure (Config G))
    (Y : I → Config G → Config (G × ℝ)) : Prop where
  marginal : ∀ i, Config.Poisson (η.prod unitLaw) (w i) (μ.map (Y i))
  joint : ∀ (n : ℕ) (f : Fin n → I), Injective f →
    μ.map (fun X i => Y (f i) X) = Measure.pi (fun i => μ.map (Y (f i)))

namespace Draw

variable (d : Draw w r) {η : Measure G} {U : Set (G × ℝ)}

omit [TopologicalSpace G] in
lemma volume (i : I) (mu : MeasurableSet U) :
    (η.prod unitLaw) (d.pull i U) = ENNReal.ofReal (w i / r) * (η.prod unitLaw) U := by
  rw [Measure.prod_apply (d.pull_meas i mu),Measure.prod_apply mu,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x => d.law i _ (mu.preimage (measurable_prodMk_left (x := x)))

variable [Group G] [IsTopologicalGroup G] [BorelSpace G] [T2Space G]
    [SigmaCompactSpace G] [IsFiniteMeasureOnCompacts η]
    {H : Subgroup G} {F : Config G → Config (G × ℝ)} (h : MarkWindow H F)
    {μ : Measure (Config G)}

lemma marginal (hμ : Config.Poisson (η.prod unitLaw) r (μ.map F))
    (hr : 0 < r) (pos : ∀ i, 0 < w i) (i : I) :
    Config.Poisson (η.prod unitLaw) (w i) (μ.map (d.act h i)) := by
  have prob := (Measure.isProbabilityMeasure_map_iff h.meas.aemeasurable).mp hμ.probability
  refine ⟨(Measure.isProbabilityMeasure_map_iff
    (d.window h i).meas.aemeasurable).mpr prob,?_⟩
  intro V mv bv
  have fin : (η.prod unitLaw) (d.pull i V) ≠ ∞ := by
    rw [d.volume i mv]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top bv.ne_top
  rw [Measure.map_apply (d.window h i).meas (Config.miss_meas mv bv),d.act_void,
    ← Measure.map_apply h.meas (Config.miss_all (d.pull_meas i mv)),
    hμ.void_finite (d.pull_meas i mv) fin,measureReal_def,d.volume i mv,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_pos (pos i) hr).le,measureReal_def]
  congr 2
  field_simp

omit [BorelSpace G] [T2Space G] [SigmaCompactSpace G] in
lemma pull_union (n : ℕ) (f : Fin n → I) (V : Fin n → Set (G × ℝ)) :
    (fun X i => d.act h (f i) X) ⁻¹' univ.pi (fun i => Config.miss (V i)) =
      F ⁻¹' Config.miss (⋃ i, d.pull (f i) (V i)) := by
  ext X
  rw [mem_preimage,mem_univ_pi]
  change (∀ i, X ∈ d.act h (f i) ⁻¹' Config.miss (V i)) ↔ _
  simp_rw [d.act_void]
  simp only [mem_preimage,Config.miss,mem_ofPred_eq,mem_iUnion]
  grind

theorem independent (hμ : Config.Poisson (η.prod unitLaw) r (μ.map F))
    (hr : 0 < r) (pos : ∀ i, 0 < w i) :
    Independent η w μ (d.act h) := by
  refine ⟨d.marginal h hμ hr pos,?_⟩
  intro n f inj
  have prob (i) := (d.marginal h hμ hr pos i).probability
  symm
  refine Measure.pi_eq_generateFrom (C := fun _ => Config.generators (G × ℝ))
    (fun _ => rfl) (fun _ => Config.generators_pi) ?_ ?_
  · intro i
    exact ⟨fun _ => univ,fun _ => ⟨∅,MeasurableSet.empty,
      ⟨∅,isCompact_empty,Subset.rfl⟩,Config.miss_empty.symm⟩,
      fun _ => measure_lt_top _ _,Set.eq_univ_of_forall fun z => mem_iUnion.mpr ⟨0,mem_univ z⟩⟩
  intro T mt
  change ∀ i, ∃ V, MeasurableSet V ∧ Config.bounded V ∧ T i = Config.miss V at mt
  choose V mv bv eq using mt
  let U (i) := d.pull (f i) (V i)
  have mu (i) : MeasurableSet (U i) := d.pull_meas _ (mv i)
  have fin (i) : (η.prod unitLaw) (U i) ≠ ∞ := by
    rw [show U i = d.pull _ _ from rfl,d.volume _ (mv i)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (bv i).ne_top
  have sep : Pairwise (Disjoint on U) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun x hx hy => ne (inj (hx.1.symm.trans hy.1))
  have mf : (η.prod unitLaw) (⋃ i, U i) ≠ ∞ := by
    rw [measure_iUnion sep mu,tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun i _ => fin i
  have q (i) : μ.map (d.act h (f i)) (Config.miss (V i)) =
      ENNReal.ofReal (Real.exp (-r * (η.prod unitLaw).real (U i))) := by
    rw [Measure.map_apply (d.window h _).meas (Config.miss_meas (mv _) (bv _)),
      d.act_void,← Measure.map_apply h.meas (Config.miss_all (mu i)),hμ.void_finite (mu i) (fin i)]
  rw [show T = fun i => Config.miss (V i) from funext eq,
    Measure.map_apply (Measurable.of_eval (fun i => (d.window h (f i)).meas))
      (MeasurableSet.univ_pi fun i => Config.miss_meas (mv i) (bv i)),
    d.pull_union h n f V,← Measure.map_apply h.meas (Config.miss_all (MeasurableSet.iUnion mu)),
    hμ.void_finite (MeasurableSet.iUnion mu) mf,
    measureReal_iUnion_fintype sep mu fin,Finset.mul_sum]
  simp_rw [q]
  have step (s : Finset (Fin n)) :
      ENNReal.ofReal (Real.exp (∑ i ∈ s, -r * (η.prod unitLaw).real (U i))) =
      ∏ i ∈ s, ENNReal.ofReal (Real.exp (-r * (η.prod unitLaw).real (U i))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le,ih]
  exact step _

end Draw
end Labels
end PoissonGroups
