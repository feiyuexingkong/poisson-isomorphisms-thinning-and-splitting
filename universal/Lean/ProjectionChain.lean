module

public import RainReference

@[expose] public section

/-! # The reference process obeys the same finite-dimensional recursion -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Rain
open Config UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
  {ρ : Measure (Config (E × ℝ))} {η : Measure E} {P : ℝ≥0 → Measure (Config E)}

omit [MeasurableSpace E] in
theorem ignore_outside {A : Set (E × ℝ)} {r s : ℝ≥0}
    (a : ∀ z : E × ℝ, z.2 ∈ Ioc (r:ℝ) (s:ℝ) → z ∈ A) :
    slab r s ∘ cut A = slab r s := by
  funext x
  refine Config.ext (Set.ext fun z => ?_)
  change (∃ t ∈ Ioc (r:ℝ) (s:ℝ), (z,t) ∈ x.pts ∩ A) ↔
    (∃ t ∈ Ioc (r:ℝ) (s:ℝ), (z,t) ∈ x.pts)
  exact ⟨fun ⟨t,h,u⟩ => ⟨t,h,u.1⟩,fun ⟨t,h,u⟩ => ⟨t,h,u,a (z,t) h⟩⟩

theorem slab_indep {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {F : Config (E × ℝ) → Ω} {G : Config (E × ℝ) → Ω'}
    (q : Poisson (base η) 1 ρ) (c : ℝ)
    (mf : Measurable F) (mg : Measurable G) (a : F ∘ cut {z | z.2 ≤ c} = F)
    (b : G ∘ cut {z | c < z.2} = G) :
    IndepFun F G ρ := by
  have m : MeasurableSet {z : E × ℝ | z.2 ≤ c} := measurableSet_le measurable_snd measurable_const
  have n : MeasurableSet {z : E × ℝ | c < z.2} := measurableSet_lt measurable_const measurable_snd
  have h := (q.indep m n (disjoint_left.mpr fun z h l => not_lt.mpr (show z.2 ≤ c from h) l)).comp mf mg
  rwa [a,b] at h

theorem projection_chain (q : Poisson (base η) 1 ρ) (hp : ∀ r, 0 < r → Poisson η r (P r)) :
    Chain P ρ projection := by
  have := q.prob
  have m (b : Rate) : Measurable (projection (E := E) b) := slab_meas _ _
  refine ⟨fun i => ?_,?_⟩
  · simpa only [tsub_zero,projection] using slab_mp q hp i.property
  intro S r b hr hs le
  have p : r.val < b.val := le
  have h := slab_mp q hp p
  have a : past projection S ∘ cut {z : E × ℝ | z.2 ≤ r.val} = past projection S := by
    funext x i
    by_cases hi : i ∈ S
    · have e : projection (E := E) i ∘ cut {z : E × ℝ | z.2 ≤ r.val} = projection i :=
        ignore_outside fun _ l => l.2.trans (show (i.val:ℝ) ≤ r.val from hs i hi)
      simp only [comp_apply,past,ite_eq_left hi]
      exact congrFun e x
    · simp [past,hi]
  have k := slab_indep q (r.val:ℝ) (past_meas m S) h.measurable a
    (ignore_outside fun _ l => l.1)
  have e := (indepFun_iff_map_prod_eq_prod_map_map (past_meas m S).aemeasurable
    h.measurable.aemeasurable).mp k
  rw [h.map_eq] at e
  exact via_extension (U := id) (W := id) (Y := slab r.val b.val) m hr
    ⟨(past_meas m S).prodMk h.measurable,e⟩ (MeasurePreserving.id _)
    (fun _ _ => EventuallyEq.rfl) (Eventually.of_forall (projection_join le.le))

end UniversalPoisson.Rain
