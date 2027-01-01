# Finite Poisson splitting in Lean 4

See [ProofStatus.md](ProofStatus.md) for the current statement map, proof coverage, pinned versions and reproduction commands. Import [FinitePoissonSplitting.lean](FinitePoissonSplitting.lean) for the library and run [Check.lean](Check.lean) to inspect the axioms of the public results.

The library proves the exact equal-intensity intervals, their extension to nearby proportions, the large-rate region, the exact half-line of feasible totals with equality cases, and the local criterion at the minimum. It also proves the realization theorem for general count tables and the cellwise sufficient criterion. The sharp two-size example is also verified. The large-intensity criterion holds with the exact zero boundary. Both component-count asymptotics and eventual finiteness of the counts hold for the original feasible sets.

* [AnalyticConstruction.md](AnalyticConstruction.md) describes the equal-rate constructions and perturbations.
* [MinimumConstruction.md](MinimumConstruction.md) gives the explicit construction at the minimum, on the short ray and across the middle interval.
* [TrialConstruction.md](TrialConstruction.md) explains the general table construction by sequential tests with distinct keys.
* [PairConstruction.md](PairConstruction.md) gives the overlap correction for selecting a pair from a triple.
* [AwayConstruction.md](AwayConstruction.md) proves uniform sufficiency above any fixed rate greater than the critical root.
* [CriticalConstruction.md](CriticalConstruction.md) describes the reserved high columns, discrete matching, local corrections and budget at equality.
* [Oscillation.md](Oscillation.md) explains the lattice phase estimates, counting of connected components and the two limiting equivalents.
* [README.initial.md](README.initial.md) preserves the original notes for the first eight lower-bound declarations.
