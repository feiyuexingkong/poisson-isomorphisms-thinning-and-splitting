module

public import IndependentPartition

@[expose] public section

/-!
# Constructing the Poisson law on a proper metric space by independent shells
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


open PoissonGroups (avoid avoid_meas process_avoid)

omit [ProperSpace E] [BorelSpace E] [MeasurableSpace E] in
lemma shell_avoid (o : E) (n : ℕ) (h : A ⊆ closedBall o (n:ℝ)) :
    assemble o ⁻¹' miss A = (↑(Finset.range (n+1)) : Set ℕ).pi
      (fun i => avoid (A ∩ shell o i)) := by
  ext f
  rw [mem_preimage,missing,Set.mem_pi]
  constructor
  · rintro u _ _ z hz ⟨a,eq⟩
    change ⌈dist z o⌉₊ = _ at eq
    subst_vars
    exact u z hz a
  intro u z hz a
  have hi : ⌈dist z o⌉₊ ∈ Finset.range (n+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_le.mpr (mem_closedBall.mp (h a))))
  exact u _ hi z hz ⟨a,rfl⟩

variable [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]

theorem poisson_exists (o : E) (a : ℝ≥0) :
    ∃ μ : Measure (Config E), Poisson η a μ := by
  let K := fun i : ℕ => closedBall o ((i:ℝ)+1)
  have pos (i) : η (K i) ≠ 0 := (measure_closedBall_pos η o (by positivity)).ne'
  have fin (i) : η (K i) ≠ ∞ := isBounded_closedBall.measure_lt_top.ne
  have prob (i) : IsProbabilityMeasure (onSet η (K i)) :=
    PoissonGroups.Config.inside_probability (pos i) (fin i)
  let κ := fun i => process (onSet η (K i)) ((a:ℝ)*η.real (K i))
  have hp (i) : 0 ≤ (a:ℝ) * η.real (K i) := mul_nonneg a.coe_nonneg measureReal_nonneg
  have probκ (i) : IsProbabilityMeasure (κ i) := process_probability _ (hp i)
  let M := Measure.infinitePi κ
  refine ⟨M.map (assemble o),poisson_of_void
    ((Measure.isProbabilityMeasure_map_iff (measurable_assemble o).aemeasurable).mpr
      (inferInstance : IsProbabilityMeasure M)) ?_⟩
  intro D m b
  obtain ⟨n,h⟩ := sub_ball o b
  let T := Finset.range (n+1)
  let B := fun i => D ∩ shell o i
  have mb (i) : MeasurableSet (B i) := m.inter (measurable_shell o _)
  have fb (i) : η (B i) ≠ ∞ := (b.subset inter_subset_left).measure_lt_top.ne
  have dis : (↑T : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr fun z hz hy => ne
      ((show ⌈dist z o⌉₊ = i from hz.2).symm.trans hy.2)
  have cov : D = ⋃ i ∈ T, B i := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun _ _ => inter_subset_left)
    exact fun z hz => mem_iUnion₂.mpr ⟨⌈dist z o⌉₊,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_le.mpr (mem_closedBall.mp (h hz)))),
      hz,rfl⟩
  have cell (i) : κ i (avoid (B i)) = ENNReal.ofReal (Real.exp (-(a:ℝ)*η.real (B i))) := by
    have sub : B i ⊆ K i := by
      rintro z ⟨_,hz⟩
      rw [← show ⌈dist z o⌉₊ = i from hz]
      exact mem_closedBall.mpr ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
    unfold κ
    rw [process_avoid (hp i) (mb i),← neg_mul,mul_assoc,← PoissonGroups.Config.volume
      (pos i) (fin i) (mb i),Set.inter_eq_self_of_subset_right sub]
  have sum : η.real D = ∑ i ∈ T, η.real (B i) :=
    (congrArg (Measure.real η) cov).trans
      (measureReal_biUnion_finset dis (fun i _ => mb i) (fun i _ => fb i))
  rw [Measure.map_apply (measurable_assemble o) (measurable_miss m b),shell_avoid o n h,
    sum,Finset.mul_sum]
  unfold M
  rw [Measure.infinitePi_pi κ (fun i _ => avoid_meas (mb i))]
  symm
  suffices ∀ s : Finset ℕ,
      ENNReal.ofReal (Real.exp (∑ i ∈ s, -(a:ℝ)*η.real (B i))) =
        ∏ i ∈ s, κ i (avoid (B i)) from this T
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le,ih,cell]

end Homogeneous
