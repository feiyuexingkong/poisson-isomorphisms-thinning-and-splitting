module

public import CriticalPoint
public import NearBoundary
public import ThresholdNecessary
public import Process
public import IntervalResults
public import LargeSplit
public import Crossing
public import CentralWindow
public import Asymptotics
public import MinimumEquations
public import Counterexample
public import PeriodSlope
public import UpperSplit
public import DiagonalIff
public import NearIff
public import ThresholdDigits
public import OscillationTheorem
public import LimitTheorem
public import AwayResult
public import PairTheorem
public import TrialCost
public import TrialJoint
public import Necessary
public import MinimumComplete
public import MinimumTheorem

@[expose] public section

/-! # Deterministic finite Poisson splitting

The imported results use the unit-interval point process. In particular
`large_split_maps` supplies measurable maps with the two prescribed laws.
The lower bound below holds even for the abstract conditional-law model.

Every deterministic partition with the specified conditional position laws
has total intensity at least that of the unique asymmetric crossing. Equality
forces that same ordered pair. The matching construction is `minimum_maps`.
See `minimum_and_neighborhood` for the local characterization.
-/
open MeasureTheory
noncomputable section
namespace FinitePoissonSplitting

variable {X : Type*} [MeasurableSpace X]

theorem minimum_lower_bound :
    ∃ u v : ℝ, Critical u v ∧ v < u ∧
      ∀ {μ : Measure X} [IsProbabilityMeasure μ]
        {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)]
        {N : X → ℕ} {A B : X → X} {a b : ℝ},
        Split μ ν N A B a b → b ≤ a →
          u+v ≤ a+b ∧ (a+b = u+v → a = u ∧ b = v) := by
  obtain ⟨u, v, p, lt⟩ := exists_critical
  refine ⟨u, v, p, lt, ?_⟩
  intro μ _ ν _ N A B a b h ord
  exact h.least ord p

end FinitePoissonSplitting
