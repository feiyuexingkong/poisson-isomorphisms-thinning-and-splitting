module

public import ForwardCost

@[expose] public section

/-! # A single Borel radius, independent of the source rate -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable {F : Process d → Process d}
open scoped Classical

def passes (Q : Poisson volume b ν) (F : Process d → Process d) (x : Process d) (n : ℕ) :=
  ∀ j ≤ 1, (Q.windows 0).Works (fun y => separate 0 (F y) j) x n

variable (Q : Poisson volume b ν) (m : Measurable F)

omit [NeZero d] in
theorem decisive (F : Process d → Process d) (x : Process d) :
    ∃ n, passes Q F x n ∨ ¬ ∃ i, passes Q F x i := by
  by_cases h : ∃ n, passes Q F x n
  · exact ⟨_,Or.inl h.choose_spec⟩
  exact ⟨0,Or.inr h⟩

def radius (Q : Poisson volume b ν) (F : Process d → Process d) (x : Process d) : ℝ≥0∞ :=
  if ∃ i, passes Q F x i then (Nat.find (decisive Q F x) : ℝ≥0∞) + 1 else ∞

local instance (d : ℕ) : Nonempty (IIDCloud.Cloud (Space d)) := ⟨∅⟩

include m
omit [NeZero d] in
theorem radius_meas : Measurable (radius Q F) := by
  have := Q.prob
  have a (n : ℕ) : MeasurableSet {x | passes Q F x n} := by
    unfold passes
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    exact (MeasurableSet.const _).imp
      (((Q.windows 0).success_meas (shell_read m j) n).preimage ((Q.windows 0).cut n))
  have b : MeasurableSet {x | ∃ k, passes Q F x k} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion a
  have c (n : ℕ) : MeasurableSet {x | passes Q F x n ∨ ¬ ∃ k, passes Q F x k} :=
    (a n).union b.compl
  exact Measurable.ite b (Measurable.find (f := fun n _ => (n:ℝ≥0∞)+1)
    (fun _ => measurable_const) c (decisive Q F)) measurable_const

omit m [NeZero d] in
theorem radius_le {x : Process d} {n : ℕ} (h : passes Q F x n) :
    radius Q F x ≤ n+1 := by
  rw [radius,ite_eq_left (show ∃ i, passes Q F x i from ⟨n,h⟩)]
  gcongr
  exact Nat.find_min' (decisive Q F x) (Or.inl h)

end UniversalPoisson.Local
