module

public import SitesBorel

@[expose] public section

/-!
# Localized tests under a homogeneous Poisson law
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


omit [BorelSpace E] [ProperSpace E] in
lemma finite_compacts (P : Poisson η a μ) : IsFiniteMeasureOnCompacts η :=
  ⟨fun _ h => lt_top_iff_ne_top.mpr (P.finite _ h.isBounded)⟩

omit [BorelSpace E] [ProperSpace E] in
lemma localized_product (P : Poisson η a μ) (ma : MeasurableSet A) (mb : MeasurableSet B)
    (dis : Disjoint A B) (mc : MeasurableSet C) (md : MeasurableSet D)
    (hc : ∀ X, cut A X ∈ C ↔ X ∈ C) (hd : ∀ X, cut B X ∈ D ↔ X ∈ D) :
    μ (C ∩ D) = μ C * μ D := by
  have := P.prob
  have h : (fun X => (cut A X,cut B X)) ⁻¹' C ×ˢ D = C ∩ D :=
    Set.ext fun X => and_congr (hc X) (hd X)
  rw [← h,← Measure.map_apply
    ((measurable_cut ma).prodMk (measurable_cut mb)) (mc.prod md),P.joint ma mb dis,
    Measure.prod_prod,Measure.map_apply (measurable_cut ma) mc,
    Measure.map_apply (measurable_cut mb) md]
  exact congrArg₂ (· * ·) (measure_congr (Eventually.of_forall (hc ·)))
    (measure_congr (Eventually.of_forall (hd ·)))

omit [BorelSpace E] [ProperSpace E] [MetricSpace E] in
lemma iid_onSet [SigmaFinite η] (ha : η A ≠ 0) (fa : η A ≠ ∞) (n : ℕ) :
    iid (onSet η A) n =
      ((η A)⁻¹)^n • ((iid η n).restrict (Set.univ.pi fun _ => A)) := by
  have := PoissonGroups.Config.inside_probability ha fa
  apply Measure.pi_eq
  intro s _
  rw [Measure.restrict_pi_pi,smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [onSet,PoissonGroups.Config.inside,smul_apply,smul_eq_mul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma process_positive {ν : Measure E} {v : ℝ} (hv : 0 < v)
    {D : Set (Cloud E)} (md : MeasurableSet D) {n : ℕ}
    (h : iid ν n (sample ⁻¹' D) ≠ 0) : process ν v D ≠ 0 := by
  rw [process,Measure.sum_apply _ md,ne_eq,tsum_eq_zero_iff]
  intro he
  have e := he n
  rw [smul_apply,smul_eq_mul,Measure.map_apply measurable_sample md] at e
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) (expTerm_pos hv _))).ne' h e

lemma positive_pattern [NullSingletonClass η] (P : Poisson η a μ) (ha : 0 < a)
    (ma : MeasurableSet A) (ba : IsBounded A) (pa : η A ≠ 0)
    (mc : MeasurableSet C) {n : ℕ}
    (h : iid η n {x | (∀ i, x i ∈ A) ∧ ofCloud (sample x) ∈ C} ≠ 0) :
    μ (cut A ⁻¹' C) ≠ 0 := by
  have := finite_compacts P
  let V := ofCloud ⁻¹' C
  have mv : MeasurableSet V := measurable_ofCloud mc
  have fp := P.finite A ba
  have e : cut A ⁻¹' C = cloud A ba ⁻¹' V :=
    Set.ext fun X => by simp only [mem_preimage,V,ofCloud_cloud]
  rw [e,(cloud_law P ma ba pa).measure_preimage mv.nullMeasurableSet]
  apply process_positive (mul_pos (NNReal.coe_pos.mpr ha) (ENNReal.toReal_pos pa fp))
    mv (n := n)
  rw [iid_onSet pa fp,smul_apply,smul_eq_mul,
    Measure.restrict_apply (mv.preimage measurable_sample)]
  refine mul_ne_zero (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr fp)) ?_
  convert h using 1
  congr 1
  ext x
  simp [V,and_comm]

end Homogeneous
