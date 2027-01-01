module

public import PointQuantifiers

@[expose] public section

/-! # Superposition of independent diffuse spatial configurations -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Tree
open Codes Config Forest

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
  {η : Measure E} {P : ℝ≥0 → Measure (Config E)} {r s : ℝ≥0}

omit [MeasurableSpace E] in
theorem count_sum {x y : Config E} (h : Disjoint x.pts y.pts) {B : Set E} (b : IsBounded B) :
    count B (join (x,y)) = count B x + count B y := by
  change ((x.pts ∪ y.pts) ∩ B).ncard = _
  rw [union_inter_distrib_right,ncard_union_eq (h.mono inter_subset_left inter_subset_left)
    (x.locallyFinite _ b) (y.locallyFinite _ b)]
  rfl

theorem join_mp (hp : ∀ r, 0 < r → Poisson η r (P r)) (hr : 0 < r) (hs : 0 < s) :
    MeasurePreserving Config.join ((P r).prod (P s)) (P (r+s)) := by
  have := (hp r hr).prob
  have := (hp s hs).prob
  refine ⟨measurable_join,law_ext fun B m b => ?_⟩
  have he : Config.join ⁻¹' miss B = miss B ×ˢ miss B := by
    ext z
    simp only [mem_preimage,in_miss,Config.join,union_inter_distrib_right,union_empty_iff,mem_prod]
  rw [Measure.map_apply measurable_join (measurable_miss m b),he,Measure.prod_prod,
    (hp r hr).avoid m b,(hp s hs).avoid m b,(hp _ (add_pos hr hs)).avoid m b,
    NNReal.coe_add,neg_add,add_mul,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

variable [SecondCountableTopology E] [OpensMeasurableSpace E] [StandardBorelSpace E]

theorem separated_meas :
    MeasurableSet {z : Config E × Config E | Disjoint z.1.pts z.2.pts} := by
  have m : MeasurableSet {z : Config E × Config E | ∃ x ∈ z.1.pts, x ∈ z.2.pts} :=
    point_exists (P := fun z : (Config E × Config E) × E => z.2 ∈ z.1.2.pts) measurable_fst
      (mem_graph.preimage (measurable_fst.snd.prodMk measurable_snd))
  simpa only [compl_ofPred,not_exists,not_and,Set.disjoint_left] using m.compl

theorem independent_separated [NullSingletonClass η]
    {μ ν : Measure (Config E)} (h : Poisson η r ν) :
    ∀ᵐ z ∂μ.prod ν, Disjoint z.1.pts z.2.pts := by
  have := h.prob
  apply (Measure.ae_prod_iff_ae_ae separated_meas).mpr
  refine Eventually.of_forall fun x => ?_
  have : Countable x.pts := x.countable_pts.to_subtype
  have a (z : x.pts) : ∀ᵐ y ∂ν, y ∈ miss {z.val} := by
    have m := measurableSet_singleton z.val
    have b : IsBounded ({z.val} : Set E) := isBounded_singleton
    apply (ae_iff_prob_eq_one (p := fun y => y ∈ miss {z.val})
      (measurableSet_setOfPred.mp (measurable_miss m b))).mpr
    change ν (miss _) = 1
    simp [h.avoid m b,measureReal_def]
  filter_upwards [ae_all_iff.mpr a] with y hy
  refine disjoint_left.mpr fun z hz h' => ?_
  have he : y.pts ∩ {z} = ∅ := hy ⟨z,hz⟩
  exact notMem_empty z (he ▸ (show z ∈ y.pts ∩ {z} from ⟨h',rfl⟩))

end UniversalPoisson.Tree
