module

public import ProjectionChain

@[expose] public section

/-! # Positive times and disjoint spatial projections across all rational cuts -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Rain
open Config UniversalPoisson.Tree UniversalPoisson.Tree.Forest

open Metric

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
  {ρ : Measure (Config (E × ℝ))} {η : Measure E} {P : ℝ≥0 → Measure (Config E)}

def tick (u : ℚ) : Rate :=
  if h : 0 < (u:ℝ) then ⟨(u:ℝ).toNNReal,Real.toNNReal_pos.mpr h⟩ else ⟨1,one_pos⟩

theorem ticks_dense {s t : ℝ} (h : 0 ≤ s) (l : s < t) :
    ∃ u : ℚ, s < ((tick u).val:ℝ) ∧ ((tick u).val:ℝ) < t := by
  obtain ⟨u,a,b⟩ := exists_rat_btwn l
  have e := h.trans_lt a
  refine ⟨u,?_⟩
  simp only [tick,dite_eq_left e,Real.coe_toNNReal _ e.le]
  exact ⟨a,b⟩

theorem slab_separated [SecondCountableTopology E] [OpensMeasurableSpace E]
    [StandardBorelSpace E] [NullSingletonClass η]
    (q : Poisson (base η) 1 ρ) (hp : ∀ r, 0 < r → Poisson η r (P r))
    (r s : Rate) :
    ∀ᵐ x ∂ρ, Disjoint (projection r x).pts (slab r.val s.val x).pts := by
  by_cases l : r.val < s.val
  · have := q.prob
    have h := slab_mp q hp l
    have m : Measurable (projection (E := E) r) := slab_meas _ _
    have k := slab_indep q (r.val:ℝ) m h.measurable (ignore_outside fun _ a => a.2)
      (ignore_outside fun _ a => a.1)
    have e := (indepFun_iff_map_prod_eq_prod_map_map m.aemeasurable h.measurable.aemeasurable).mp k
    rw [h.map_eq] at e
    have b : MeasurePreserving (fun x => (projection r x,slab r.val s.val x)) ρ
        ((ρ.map (projection r)).prod (P (s.val-r.val))) := ⟨m.prodMk h.measurable,e⟩
    exact b.quasiMeasurePreserving.ae (independent_separated (hp _ (tsub_pos_of_lt l)))
  · refine Eventually.of_forall fun x => disjoint_left.mpr fun z _ hz => ?_
    obtain ⟨t,a,_⟩ := hz
    exact not_lt_of_ge (show (s.val:ℝ) ≤ r.val from le_of_not_gt l) (a.1.trans_le a.2)

theorem times_positive [SecondCountableTopology E] [BorelSpace E] [Nonempty E]
    (q : Poisson (base η) 1 ρ) :
    ∀ᵐ x ∂ρ, ∀ z ∈ x.pts, 0 < z.2 := by
  let o : E × ℝ := (Classical.ofNonempty,0)
  let A := univ (α := E) ×ˢ Iic (0:ℝ)
  have ma : MeasurableSet A := MeasurableSet.univ.prod measurableSet_Iic
  have na : base η A = 0 := by
    rw [base,Measure.prod_prod,Measure.restrict_apply measurableSet_Iic,
      Set.Iic_inter_Ioi,Set.Ioc_self,measure_empty,mul_zero]
  have := q.prob
  have part (n : ℕ) : ∀ᵐ x ∂ρ, x ∈ miss (A ∩ closedBall o (n:ℝ)) := by
    have m := ma.inter (measurableSet_closedBall (x := o) (ε := (n:ℝ)))
    have b := isBounded_closedBall.subset (inter_subset_right (s := A)
      (t := closedBall o (n:ℝ)))
    have h := measure_mono_null inter_subset_left (t := A) (s := A ∩ closedBall o (n:ℝ)) na
    apply (ae_iff_prob_eq_one (p := fun x => x ∈ miss (A ∩ closedBall o (n:ℝ)))
      (measurableSet_setOfPred.mp (measurable_miss m b))).mpr
    change ρ (miss _) = 1
    simp [q.avoid m b,measureReal_def,h]
  filter_upwards [ae_all_iff.mpr part] with x hx z hz
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (dist z o)
  exact notMem_empty z ((in_miss x).mp (hx n) ▸
    (show z ∈ x.pts ∩ (A ∩ closedBall o (n:ℝ)) from
      ⟨hz,⟨mem_univ _,h⟩,mem_closedBall.mpr hn.le⟩))

end UniversalPoisson.Rain
