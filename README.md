# Poisson and renewal processes: isomorphisms, thinning and splitting

When can a deterministic map change the intensity of a Poisson process while preserving enough information to recover the original sample? What changes if the map must leave every retained point in place?

These five manuscripts and their Lean 4 proofs address questions posed by Angel, Holroyd and Soo (2011), Soo and Wilkens (2019), Spinka (2022), and Wilkens (2023).

**[Papers, TeX and BibTeX](papers/README.md)** · [Lean verification](#reproduce-a-check) · [Repository citation](CITATION.cff)

**Caocheng Wang**  
Department of Mathematical Sciences, Tsinghua University  
[wcc23@mails.tsinghua.edu.cn](mailto:wcc23@mails.tsinghua.edu.cn)

## Finitary isomorphisms

A finitary map determines the output in a bounded region by inspecting an almost surely finite neighborhood of the input. The size of that neighborhood may depend on the sample.

### 1. Can the code respect time reversal?

[Spinka, Question 12](https://arxiv.org/pdf/1912.03786#page=11) asks whether the isomorphism in [Theorem 3](https://arxiv.org/pdf/1912.03786#page=2) can commute with reflections. For a stationary renewal process on the line with positive, absolutely continuous gaps and an exponential tail, the answer is yes. The target can be a homogeneous Poisson process of any positive rate. Both maps are finitary and commute with every isometry on every input. They are inverse almost surely.

[Paper 1 (PDF)](papers/01-reflection-equivariant-finitary-isomorphisms-of-renewal-point-processes.pdf) · [Main theorem](reflection/Lean/Exact.lean) · [Proof guide](reflection/Lean/README.md)

### 2. Can one map work at every input intensity?

[Soo and Wilkens, §4.4, Question 1](https://arxiv.org/pdf/1805.04600#page=26) ask about two source rates and one fixed target rate. One finitary forward map works for every positive source rate. Given the source rate, a measurable inverse recovers the original sample. Requiring a finitary inverse changes the answer. Even two distinct source rates rule it out for either source. The sharp forward prediction bound in the paper concerns the specific construction.

[Paper 2 (PDF)](papers/02-source-universal-poisson-isomorphisms.pdf) · [Overview](universal/OVERVIEW.md) · [Construction](universal/Lean/SharpRain.lean) · [Inverse obstruction](universal/Lean/Euclidean.lean)

## Splitting and thinning

Thinning selects a subset of the input points. Splitting also prescribes the law of the complementary subset. Each subset must be a Poisson process of the specified intensity. The two subsets need not be independent.

### 3. When can a finite Poisson process be split?

[Angel, Holroyd and Soo, Question 4](https://arxiv.org/pdf/0912.0047#page=16) ask for the feasible intensity pairs on the unit interval. The paper gives a necessary and sufficient condition when the larger output intensity is sufficiently large, uniformly in the smaller one. It also determines how the number of feasible intervals grows as the ratio of the smaller intensity to the larger tends to zero. The general bounded-parameter classification remains open.

[Paper 3 (PDF)](papers/03-deterministic-splitting-of-a-finite-poisson-process.pdf) · [Proof guide](finite/Lean/ProofStatus.md)

### 4. Which groups admit equivariant splitting?

[Wilkens, Question 2](https://arxiv.org/pdf/2112.10267#page=33) isolates nondiscrete, noncompact, locally compact second countable groups with no noncompact compactly generated open subgroup. In this remaining case, a fixed window suffices for unmarked splitting at any positive complementary intensities. The paper also treats part of Question 3 by classifying volume-preserving affine symmetries over non-Archimedean local fields.

[Paper 4 (PDF)](papers/04-poisson-splitting-on-locally-compact-groups.pdf) · [Proof guide](groups/Lean/README.md)

### 5. Which symmetries can thinning preserve?

[Angel, Holroyd and Soo, Questions 1–3](https://arxiv.org/pdf/0912.0047#page=14) ask how symmetry restricts thinning. The paper gives exact intensity criteria for all isometries of the circle and for rotations or all isometries of the two-sphere. It determines the minimum total variation error when symmetry prevents an otherwise feasible thinning. For more general actions it gives sufficient conditions and counterexamples.

[Paper 5 (PDF)](papers/05-equivariant-thinning-of-finite-point-processes.pdf) · [Proof guide](thinning/Lean/ProofStatus.md)

## AI assistance

OpenAI Codex was used extensively in proof discovery, mathematical argumentation, manuscript preparation and Lean formalization. The sources and instructions below support independent verification.

## Reproduce a check

Use Lean 4.37.1 with the dependencies in each project's `lakefile.toml`. Run the following commands in the selected `Lean` directory. The first two steps require network access unless the dependencies are already available.

```sh
lake update
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Check.lean
```

Each `Check.lean` prints the axioms of the declarations chosen for the audit. Across the five projects, 2,031 of the 2,033 reports use only `propext`, `Classical.choice` and `Quot.sound`, and two require no axioms. The clean builds for reflection, universal, finite, groups and thinning checked 152, 226, 262, 324 and 365 Lean files respectively, including each check file. Project files are counted separately even where proofs overlap.

The number of axiom reports includes intermediate lemmas. The four original papers have 50 indexed statements. The renewal project audits all its named public lemmas and theorems. Some Lean proofs use a different argument from the manuscript. The complexity proof uses [Senellart's descriptive-complexity library](https://github.com/PierreSenellart/descriptive-complexity/tree/675b4309f9e0f8c7ac6ac6c2c7a8b8c2f259449e), with existential second-order logic for NP and ordered first-order reductions. Its [Apache 2.0 license](thinning/Lean/LICENSE-descriptive-complexity.txt) accompanies the adapted code. The archive includes the Lean sources and the manuscript snapshots. The toolchain and dependencies are separate.

## Checking a download

From the repository root run `python verify.py` to compare the distribution files with [SHA256SUMS](SHA256SUMS). This uses only the Python standard library. To check a saved axiom report as well, run `python verify.py --audit reflection reflection/Lean/Axioms.txt`. For a different project use its directory name and a UTF-8 log from the last Lean command above. A matching digest confirms the snapshot. Rebuilding the project checks the proofs.

The release keeps the original line endings. If you edit the files for a new edition, regenerate the manifest for that edition. The [release notes](RELEASES.md) give the build and scope of this snapshot.

## Licensing

The manuscripts, TeX sources and original documentation are licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The Lean proofs, verification script and build configuration are licensed under [Apache 2.0](LICENSES/Apache-2.0.txt). See [license scope and third-party notices](LICENSE.md).
