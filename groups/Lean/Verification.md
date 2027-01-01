# Verification of the group splitting formalization

This package contains one Lean project. Its 15 principal statements
correspond to the theorem, corollary and proposition labels in version 3
of *Poisson splitting on locally compact groups*. The table in
[README.md](README.md) links each label to one or more Lean declarations
and describes the intermediate results used by the implementation.

## Contents and dependencies

* [PoissonSplittingGroups.lean](PoissonSplittingGroups.lean) and its transitive
  imports account for 323 project modules.
  [Check.lean](Check.lean) is the separate axiom audit, giving 324 Lean
  sources in the package.
* [lean-toolchain](lean-toolchain) selects Lean 4.37.1.
  [lakefile.toml](lakefile.toml) pins Mathlib to revision
  `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
  There are 45 distinct direct Mathlib module imports across the project.
* All project-local dependencies are included as Lean source.
  A first build requires access to the Lean toolchain and the pinned
  Mathlib revision with its dependencies, either installed beforehand or
  downloadable. The package contains no compiled modules or build cache.
* The distribution archive contains a SHA256SUMS manifest for the Lean
  sources, build files and verification documents. Run
  `sha256sum -c SHA256SUMS` within the unpacked project to check the files.

## Reproduction

With elan installed, run the following commands from the directory
containing `lakefile.toml`. The first two commands fetch the pinned
dependencies and their compiled cache.

```sh
lake update
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Check.lean
```

The separate audit has 188 distinct `#print axioms` commands. Their
output is recorded in [Axioms.txt](Axioms.txt) in source order.
Every entry lists exactly `propext`, `Classical.choice` and `Quot.sound`.
These are Lean's standard propositional extensionality, choice and
quotient soundness axioms.

## Recorded check

A clean Linux verification compiled the sources in import order with
Lean 4.37.1, treating warnings as errors. The pinned Mathlib modules
were precompiled. The run disabled all project-module cache hits and
compiled the aggregate and audit, then a second run repeated the
audit to record the individual axiom output.

| Run | Compiled | Reused project modules | Unfinished | Axiom entries |
| --- | ---: | ---: | ---: | ---: |
| Clean build and audit | 324 | 0 | 0 | 188 |
| Repeat audit | 1 | 323 | 0 | 188 |

For the Riemannian corollary the finite-family construction uses
small distortion metric charts. The proof of the conclusion allows a
different number of frame points from the argument in the manuscript.
The separate hyperboloid construction proves the full conclusion in
each positive dimension without a classification of homogeneous spaces.
