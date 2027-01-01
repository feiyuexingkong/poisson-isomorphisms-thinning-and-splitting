module

public import Sufficient

@[expose] public section

/-! # Prediction by exterior deletion -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

def errors (μ : Measure (Process d)) (F : Process d → Process d) (R : ℝ) : Set ℝ :=
  {a | ∃ f : Process d → Process d, Measurable f ∧
    a = μ.real {x | f (cut (ball 0 R) x) ≠ cut (ball 0 1) (F x)}}

def loss (μ : Measure (Process d)) (F : Process d → Process d) (R : ℝ) : ℝ :=
  sInf (errors μ F R)

variable {F : Process d → Process d} {W : Process d → ℝ≥0∞} {R : ℝ}

omit [NeZero d] in
theorem Sufficient.loss_le [IsFiniteMeasure μ] (e : Sufficient F W) (m : Measurable F) :
    loss μ F R ≤ μ.real {x | ENNReal.ofReal R < W x} := by
  let f := cut (ball 0 1) ∘ F
  refine le_trans (csInf_le (s := errors μ F R) ?_ ⟨f,(measurable_cut measurableSet_ball).comp m,
    rfl⟩) ?_
  · exact ⟨0,by rintro _ ⟨_,_,rfl⟩; exact measureReal_nonneg⟩
  refine measureReal_mono ?_
  intro x h
  exact lt_of_not_ge fun l => h (e _ _ _ l (cut_cut Subset.rfl _))

end UniversalPoisson.Local
