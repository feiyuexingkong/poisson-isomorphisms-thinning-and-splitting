module

public import PoissonShells
public import Slab

@[expose] public section

/-! # Existence of the reference Poisson process on strictly positive time -/
open MeasureTheory Function Set Filter ProbabilityTheory Bornology
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Rain
open Config UniversalPoisson.Tree UniversalPoisson.Tree.Forest

open Metric

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
  {η : Measure E} [IsFiniteMeasureOnCompacts η] [η.IsOpenPosMeasure]

theorem reference (o : E) : ∃ ρ, Poisson (base η) 1 ρ := by
  have : IsFiniteMeasureOnCompacts (base η) := by unfold base; infer_instance
  have : NullSingletonClass (base η) := by unfold base; infer_instance
  apply poisson_exists (o,(1:ℝ))
  intro i
  have sub : closedBall o 1 ×ˢ Ioc (0:ℝ) 1 ⊆ closedBall (o,(1:ℝ)) ((i:ℝ)+1) := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    rw [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,abs_le]
    have e := mem_closedBall.mp hz
    obtain ⟨a,b⟩ := ht
    dsimp only
    constructor
    · exact e.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  apply ne_of_gt
  apply lt_of_lt_of_le _ (measure_mono sub)
  rw [base,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left Ioc_subset_Ioi_self,Real.volume_Ioc,sub_zero]
  exact ENNReal.mul_pos (measure_closedBall_pos η o zero_lt_one).ne'
    (by simp)

end UniversalPoisson.Rain
