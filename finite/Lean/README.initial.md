# Finite Poisson splitting in Lean 4

This project proves necessary conditions on any deterministic partition of a
finite Poisson process into two processes with prescribed Poisson marginal
laws. It proves the sharp **lower bound** on the total input intensity and
uniqueness of the ordered pair at equality. The construction attaining the
bound is a separate proof in the paper.

## Model

The type X represents configurations. Its size function N and the two
deterministic maps A and B are measurable. The three distributions share
the same conditional position law ν n given size n. The input measure μ and
each ν n are probability measures. The predicate `Split` requires additivity of
the two counts on every input. If one side is empty, the other map returns
the entire input point for point. These are consequences of a partition.
The proofs need no extra relation between the two maps.

## Statements

* [Obstructions.lean](Obstructions.lean) derives endpoint dominance from
  conditional laws. The theorem `Split.one_point` proves summability and the
  required bound on the sum of the positive tail deficits beyond the
  logarithmic cutoff. `Split.parity_independence` proves independence of the
  two even-count events by summing the actual Poisson masses using the cosh
  series. `Split.short_obstructions` derives both inequalities for totals
  below three.
* [Least.lean](Least.lean) compares the two constraints away from their
  common zero. `Split.least` gives the lower bound and the forced equality
  case for any pair satisfying the explicit `Critical` predicate.
* [CriticalPoint.lean](CriticalPoint.lean) proves existence and uniqueness
  of this pair, with the smaller intensity strictly smaller than the larger.
  Write t for half the smaller intensity. The proof brackets t between
  log(3/2) and log 2 and uses the intermediate value theorem.
* [FinitePoissonSplitting.lean](FinitePoissonSplitting.lean) combines these
  results into `minimum_lower_bound`. No approximate value of the critical
  intensity is used in the formal result.

## Reproduce

Use Lean 4.37.1 and the mathlib commit pinned in [lakefile.toml](lakefile.toml).
From this directory with Lake on the path, run

~~~sh
lake update
lake exe cache get Mathlib.Analysis.SpecialFunctions.Trigonometric.Series Mathlib.MeasureTheory.Integral.Prod Mathlib.Analysis.SpecialFunctions.Exp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring
lake --wfail build
lake env lean Check.lean
~~~

The reference run used an offline local checkout at the pinned commit.
The last command prints the axioms for eight declarations. The expected set
is `propext`, `Classical.choice`, `Quot.sound` for each declaration.

## Boundary of this verification

This formalization does not construct Poisson point configurations. It uses
a count function and the conditional law identity directly. The upper
bounds, the sufficient direction at large intensity, the count tables, the
number of connected components and the interval arithmetic proof of
attainability have not been formalized here. The Python certificates are
independent executables, external to Lean.
