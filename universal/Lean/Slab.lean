module

public import PathLaw
public import SpaceTime

@[expose] public section

/-! # Projected restrictions of the space-time Poisson process -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Rain
open Config UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]

def slab (r s : ℝ≥0) (x : Config (E × ℝ)) : Config E where
  pts := {z | ∃ t ∈ Ioc (r:ℝ) (s:ℝ), (z,t) ∈ x.pts}
  locallyFinite B b := by
    have f := x.locallyFinite (B ×ˢ Ioc (r:ℝ) (s:ℝ))
      (b.prod (isCompact_Icc.isBounded.subset Ioc_subset_Icc_self))
    apply (f.image Prod.fst).subset
    rintro z ⟨⟨t,h,h'⟩,a⟩
    exact ⟨(z,t),⟨h',a,h⟩,rfl⟩

def projection (b : Rate) : Config (E × ℝ) → Config E := slab 0 b.val

omit [MeasurableSpace E] in
theorem slab_miss (r s : ℝ≥0) (B : Set E) :
    slab r s ⁻¹' miss B = miss (B ×ˢ Ioc (r:ℝ) (s:ℝ)) := by
  ext x
  rw [mem_preimage,in_miss,in_miss,eq_empty_iff_forall_notMem,eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨z,t⟩ ⟨a,c,b⟩
    exact h z ⟨⟨t,b,a⟩,c⟩
  · rintro h z ⟨⟨t,b,a⟩,c⟩
    exact h (z,t) ⟨a,c,b⟩

theorem slab_meas (r s : ℝ≥0) : Measurable (slab (E := E) r s) := by
  apply measurable_generateFrom (s := generators E)
  rintro _ ⟨B,hb,bb,rfl⟩
  rw [slab_miss]
  exact measurable_miss (hb.prod measurableSet_Ioc)
    (bb.prod (isCompact_Icc.isBounded.subset Ioc_subset_Icc_self))

omit [MeasurableSpace E] in
theorem projection_join {r b : Rate} (h : r ≤ b) (x : Config (E × ℝ)) :
    projection b x = Config.join (projection r x,slab r.val b.val x) := by
  refine Config.ext (Set.ext fun z => ?_)
  have h' : (r.val : ℝ) ≤ b.val := h
  change (∃ t ∈ Ioc (↑(0:ℝ≥0) : ℝ) (b.val:ℝ), (z,t) ∈ x.pts) ↔
    (∃ t ∈ Ioc (↑(0:ℝ≥0) : ℝ) (r.val:ℝ), (z,t) ∈ x.pts) ∨
      (∃ t ∈ Ioc (r.val:ℝ) (b.val:ℝ), (z,t) ∈ x.pts)
  simp only [NNReal.coe_zero,mem_Ioc]
  constructor
  · rintro ⟨t,⟨a,c⟩,d⟩
    rcases le_or_gt t (r.val:ℝ) with e|e
    · exact Or.inl ⟨t,⟨a,e⟩,d⟩
    · exact Or.inr ⟨t,⟨e,c⟩,d⟩
  · rintro (⟨t,⟨a,c⟩,d⟩|⟨t,⟨a,c⟩,d⟩)
    · exact ⟨t,⟨a,c.trans h'⟩,d⟩
    · exact ⟨t,⟨lt_of_le_of_lt r.val.coe_nonneg a,c⟩,d⟩

variable {ρ : Measure (Config (E × ℝ))} {η : Measure E} {P : ℝ≥0 → Measure (Config E)}

theorem slab_mp (q : Poisson (base η) 1 ρ) (hp : ∀ r, 0 < r → Poisson η r (P r))
    {r s : ℝ≥0} (h : r < s) :
    MeasurePreserving (slab r s) ρ (P (s-r)) := by
  have := q.prob
  refine ⟨slab_meas _ _,law_ext fun B m b => ?_⟩
  have k := b.prod (show IsBounded (Ioc (r:ℝ) (s:ℝ)) from
    isCompact_Icc.isBounded.subset Ioc_subset_Icc_self)
  rw [Measure.map_apply (slab_meas _ _) (measurable_miss m b),slab_miss,
    q.avoid (m.prod measurableSet_Ioc) k,(hp _ (tsub_pos_of_lt h)).avoid m b]
  have sub : Ioc (r:ℝ) (s:ℝ) ⊆ Ioi 0 := fun _ u => lt_of_le_of_lt r.coe_nonneg u.1
  rw [measureReal_def,base,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left sub,Real.volume_Ioc,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (show (r:ℝ) ≤ s from h.le)),
    NNReal.coe_sub h.le,NNReal.coe_one,measureReal_def]
  congr 2
  ring

end UniversalPoisson.Rain
