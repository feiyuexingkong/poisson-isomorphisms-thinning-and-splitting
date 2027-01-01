# Lean verification of finite Poisson splitting

This index supersedes the coverage notes in the original [README](README.initial.md). The theorem names in the table lie in `FinitePoissonSplitting`. Import [FinitePoissonSplitting.lean](FinitePoissonSplitting.lean) for the public statements.

## Model

[ProcessLaw.lean](ProcessLaw.lean) mixes unordered independent samples with Poisson weights. For a diffuse base probability measure on a standard Borel space, sample collisions have probability zero. [Process.lean](Process.lean) defines `Admits ν a b` for positive intensities, measurable functions partitioning every finite cloud, and equality of both pushforward process laws. The predicate `Feasible` uses the uniform law on the closed unit interval. No independence of the two output processes is required. The lemma `Admits.split` yields the conditional position laws used by the necessary conditions.

## Main results

| Manuscript statement | Lean entries and scope |
| --- | --- |
| `thm:main` | [DiagonalIff.lean](DiagonalIff.lean) proves both closed intervals, root existence and uniqueness in `diagonal_interval`. See `diagonal_exact_maps` for the two functions and `diagonal_diffuse_iff` for general base laws. |
| `thm:near` | [NearIff.lean](NearIff.lean) proves `near_interval` with the two moving intervals, closed endpoints and a single neighborhood of one half. The equal split is isolated from both sides at total $2\log4$, and an unequal split exists there by `isolated_two_sided`. |
| `thm:large` | [LargeSplit.lean](LargeSplit.lean) proves `large_split_maps` and `diffuse_large` for $a>0$ and $a\ge b\ge3\sqrt a$. The ray form is `every_fixed_ratio`. See also `every_fixed_proportion` for the fraction of the total. |
| `thm:minimum` | [MinimumComplete.lean](MinimumComplete.lean) proves `minimum_complete`, including the unique solution to the stated equations, the exact minimum, its ordered equality case, its rational bounds and the local equivalence. See `minimum_maps`, `minimum_total_exact` and `minimum_equality` for arbitrary diffuse standard Borel probability spaces. The full global equivalence is `minimum_iff`, with `minimum_exact_set` and `minimum_exact_maps` for the set and the actual partitions. |
| `prop:necessary` | [Necessary.lean](Necessary.lean) proves `Split.necessary`, including the one-point cell lower bound, nonnegativity of the scalar test, the expected excess identity and [uniform convergence](UniformTail.lean) over all $0<b\le M$. |
| `thm:trial` | [TrialJoint.lean](TrialJoint.lean) proves `Roles.trial` for arbitrary summable count masses and diffuse standard Borel probability spaces. Both pushforwards and every joint count mass appear in `Roles.Realizes`. See [TrialConstruction.md](TrialConstruction.md) for the cyclic inspection argument. |
| `thm:real` | [TrialCost.lean](TrialCost.lean) proves `Roles.realization` with the individual price formula, its upper bound, and the sufficient cellwise budget condition. |
| `prop:pair` | [PairTheorem.lean](PairTheorem.lean) proves `Pairs.pair_result`, including the exact threshold, the universal total variation lower bound and its attainment with the exact second output law for the integer ratios. See [PairConstruction.md](PairConstruction.md). |
| `prop:compact` | [AwayResult.lean](AwayResult.lean) proves `Completion.compact_interval`. The stronger `Completion.uniform_above` covers all $c\le b\le a$ for each $c>b_0$ and all sufficiently large $a$. See [AwayConstruction.md](AwayConstruction.md). |
| `thm:limit` | [LimitTheorem.lean](LimitTheorem.lean) proves `limit_theorem`, including the uniform equivalence, finite support, uniqueness of the limiting root and both uniform assertions on either side of the root. `limit_iff` applies to arbitrary diffuse standard Borel probability spaces. See [CriticalConstruction.md](CriticalConstruction.md). |
| `thm:oscillation` | [OscillationTheorem.lean](OscillationTheorem.lean) proves `oscillation_theorem`, the two asymptotic equivalents for the numbers of connected components. The count on rays covers all positive $a$. The fixed-rate assertion holds for every sufficiently large fixed cutoff. Both component sets are eventually finite and `Oscillation.ray_unbounded` gives divergence along rays. [ThresholdDigits.lean](ThresholdDigits.lean) checks the quoted decimal bounds for the critical root and the leading coefficient. See [Oscillation.md](Oscillation.md). |

The counterexample `test_insufficient` in [Counterexample.lean](Counterexample.lean) proves that $V>0.12$ at $(1.7,1)$ while the parity gap is below $-0.12$, excluding a split there.

## Proof choices

[AnalyticConstruction.md](AnalyticConstruction.md) describes the explicit tables, purification and cancellation arguments for the diagonal and its perturbations. [MinimumConstruction.md](MinimumConstruction.md) gives the replacement for the LOW certificate. The proof of the least total uses a monotone fixed point for the infinite tail and explicit decisions at sizes one through five. [MidAdmits.lean](MidAdmits.lean) replaces both MID systems with the fixed proportion $87/125$, a different singleton rule and two triple tests.

The numerical scripts and the manuscript are unchanged. The interval proofs use specialized deterministic realization lemmas. The general realization results are proved separately. The numerical certificate programs remain outside this verification.

## Shared sources

The sibling directories are projects in the same research workspace. This project carries local copies and compiles independently of those directories. [SharedModules.sha256](SharedModules.sha256) records the SHA-256 digest of the 37 original shared modules also present by name in `群上泊松分裂/Lean`. At comparison time 32 had identical contents. The five distinct local versions are `Endpoint`, `LayerSequence`, `CompactSplit`, `ThreeMoves` and `ThreeSplit`. In particular the local endpoint and layer argument permits the cutoff $m=1$ with the sharper budget $2P_n+u_n\le Q_n$. The original count-plan interface for $m\ge2$ is retained.

The common unordered-cloud and purification files also shared with `英文研究稿/Lean` are `IIDCloud`, `CloudRule`, `CubeCost`, `CubeGain`, `CubeMeasure`, `CubeWave`, `PairBalance`, `PairCuts`, `PairSelection`, `Purification` and `Rectangles`. `IIDCloud` is identical to the file in `同一映射的泊松同构/Lean`. The local `ProcessLaw` matches the group project. The additional shared files `KernelCode`, `Quantile` and `UniformReal` come from `同一映射的泊松同构/Lean`.

## Reproduction

Use [lean-toolchain](lean-toolchain) for Lean 4.37.1 and [lakefile.toml](lakefile.toml) for mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. In a fresh checkout, obtain the pinned dependency and its cache before building. Run the commands in this directory.

~~~sh
lake update
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Check.lean
~~~

The reference verification used the pinned offline modules and direct Lean compilation with warnings as errors. The library contains 261 Lean source modules. [Check.lean](Check.lean) lists 327 declarations. The clean build on 2027-01-01 compiled all 262 files from source against the pinned library dependency. All 327 distinct declarations printed exactly the three axioms `propext`, `Classical.choice` and `Quot.sound`. The standalone source archive includes a `SHA256SUMS` manifest. Verify its contents from the extracted library directory with `sha256sum -c SHA256SUMS`.
