# Reflection-equivariant finitary isomorphisms of renewal point processes

This project addresses [Question 12 of Spinka](https://arxiv.org/pdf/1912.03786#page=11), with the assumptions of [Theorem 3](https://arxiv.org/pdf/1912.03786#page=2). The [paper](../../papers/01-reflection-equivariant-finitary-isomorphisms-of-renewal-point-processes.pdf) gives the argument and the [TeX source](../paper.tex) includes three additional files.

## Start here

- [Exact.lean](Exact.lean) contains `RenewalSymmetry.spinka_exact` and `RenewalSymmetry.renewal_exact`. The former gives an isomorphism to a homogeneous Poisson point process at any prescribed positive rate. The latter treats a pair of stationary renewal processes.
- [Main.lean](Main.lean) isolates the original almost sure version as `RenewalSymmetry.spinka_question_12`. [Reflection.lean](Reflection.lean) exhibits the target as the stationary renewal process with exponential gaps.
- [PalmWindows.lean](PalmWindows.lean) defines `Windows`, `Iso` and `Iso.Exact`. A radius is finite almost surely. When finite it fixes the output on the requested bounded window against **every** exterior completion. Both inverse identities are almost sure. In the strongest version both maps commute with every isometry at every input.
- [PalmConfig.lean](PalmConfig.lean) defines the measurable space of all locally finite simple point configurations. [PalmRealize.lean](PalmRealize.lean) implements the unlabelled stationary renewal law. [PalmStationary.lean](PalmStationary.lean) proves probability, stationarity and invariance under reflection.
- [ForwardPoisson.lean](ForwardPoisson.lean) specifies the Poisson law by the probability generating functional on all translated bounded intervals. [PoissonCountPGF.lean](PoissonCountPGF.lean) gives the joint count generating function on arbitrary finite disjoint bounded Borel families. Appendix A interprets its coefficients by ordinary uniqueness of power series.

## Where each step is proved

| Step in the manuscript | Lean entry points |
|---|---|
| Typical points, stationarity and parsing | [Palm inversion](PalmInversion.lean), [change of reference](PalmRebase.lean), [two-way parsing](PalmParsingBridge.lean) |
| Conditional encoding using adjacent lengths | [conditional code](CodeCompression.lean), [orientation](CodeOrientation.lean), [stationary code](CodeBridge.lean) |
| Independent marks from unmarked input | [symmetric cuts](MarkerCut.lean), [iid words](MarkerStreams.lean), [concatenation](MarkerGlue.lean), [joint density](MarkerDensity.lean), [marking](MarkerBridge.lean) |
| Inward arrows, conditional word law | [records](SegmentRecords.lean), [stationary disintegration](CodeWhole.lean), [marked process](CodeMarkedBridge.lean) |
| First-success transformation | [positive coefficients](HalfSeries.lean), [submeasure](Reweighted.lean), [matching](Decoration.lean), [two isomorphisms](CodeReach.lean) |
| Analytic estimates | [smoothing](HazardSegments.lean), [lower bound](HazardBridge.lean), [upper bound](HazardUpper.lean), [common law](HazardCommon.lean), [exponential tails](HazardTail.lean) |
| Composition on the suspensions | [marked](CodeChain.lean), [unmarked](Unmarked.lean) |
| Extension to arbitrary configurations | [Borel certification](PalmSeparation.lean), [completion](PalmCompletion.lean), [nearest points](PalmAnchors.lean), [exact equivariance](PalmExact.lean) |
| Identifying the target | [future gaps](ForwardSequence.lean), [arrival times](PoissonPGFL.lean), [point sets](ForwardLocations.lean), [generating functional](ForwardPoisson.lean) |

## Reproduce the audit

Run in this directory with the version in [lean-toolchain](lean-toolchain) and the mathlib revision in [lakefile.toml](lakefile.toml).

```sh
lake update
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Check.lean
```

[Check.lean](Check.lean) imports all four terminal modules and requests 991 axiom reports for named lemmas and theorems. The project has 151 library modules plus this check file. The admissible axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit counts proof declarations, many of them intermediate lemmas. The standalone two-gap code in [CutEncode.lean](CutEncode.lean) illustrates conditional splitting. The main proof uses the whole-word argument in [MarkerDensity.lean](MarkerDensity.lean).

The files prefixed by `Code` include local copies and adaptations of real quantile and Borel coding utilities in the source-universal Poisson project. They keep the original `UniversalPoisson.Codes` namespace so this project builds on its own.
