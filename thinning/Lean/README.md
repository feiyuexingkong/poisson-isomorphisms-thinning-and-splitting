# Equivariant thinning

This Lean 4 project covers all twenty numbered theorems, propositions and corollaries of the English manuscript. [ProofStatus.md](ProofStatus.md) maps each result to its Lean declarations. The arbitrary-count criterion uses measures on configurations with the counting sigma-field. Inclusion and equivariance hold on every configuration. The criterion requires no topology on the group.

## Main statements

- [ThinningIff.lean](ThinningIff.lean) proves `EquivariantThinning.thinning_iff_inequalities` (Theorem 2.1). For arbitrary probability mass functions `p` and `q`, a diffuse probability on a standard Borel space and a family of preserving Borel bijections satisfying (D), the existence of a single equivariant Borel thinning taking the mixed iid law of `p` to that of `q` is equivalent to the two count inequalities. The record form is `thinning_iff`. The theorem `thinning_necessary` in [Necessary.lean](Necessary.lean) omits (D).
- [OrderCloud.lean](OrderCloud.lean) proves `Ordering.order_on_cloud` (Proposition 4.1). The domain, ordering and uniform variable live on unordered configurations. The conditional identity allows all Borel tests against every deletion. [OrderProduct.lean](OrderProduct.lean) computes the joint product law of each strict prefix and the uniform variable. [OrderRows.lean](OrderRows.lean) implements arbitrary distributions on smaller counts.
- [PairRule.lean](PairRule.lean) defines the supremum in `tau` over all admissible orientations, proves the singleton upper bound for any thinning, and turns the balanced ordered-pair law into the full configuration law including the empty output.
- [PoissonUniversal.lean](PoissonUniversal.lean) proves `universal_iff` (Corollary 2.2, Question 3). It starts from the Poisson mass function and constructs the unrestricted thinning at intensities 1 and 1 − log 2. `universal_necessary` omits (D). Under (D), `all_laws_of_tau_zero` also treats arbitrary count distributions.
- [SphereCriteria.lean](SphereCriteria.lean) proves `Sphere.circle_isometries`, `Sphere.sphere_rotations` and `Sphere.sphere_isometries` (Questions 1–2 and the circle and sphere part of Corollary 2.3). The laws use normalized Euclidean surface measure. Rotations are restrictions of determinant-one orthogonal maps. The full isometry group is defined by the metric on the sphere.

- [FlatTorus.lean](FlatTorus.lean) treats the quotient by any discrete additive subgroup with compact quotient. It proves `Flat.torus_isometries` for the quotient metric and Haar probability. [CompactAction.lean](CompactAction.lean) proves `CompactAction.tau_eq` for every compact group acting continuously on a compact metric space.
- [CubeUniform.lean](CubeUniform.lean) contains `EquivariantThinning.Cube.invariant_cut_theorem`. For a finite nonempty index type, a family of probability measures on one measurable space, and any set of measurable equivalences preserving every coordinate law, the following are equivalent.
  1. An invariant measurable real code has diffuse conditional law given all coordinates but any one.
  2. Every measurable invariant density between zero and one supported in an invariant set has an invariant indicator inside that set with the same integrals against **every** bounded measurable test omitting one coordinate.
  3. An invariant measurable variable has conditional distribution function `t ↦ t` on the unit interval given any such set of coordinates.
- [CubePair.lean](CubePair.lean) proves `Cube.cuts_of_pair`. If a measurable invariant statistic of a pair has diffuse law in its second argument for almost every first argument, the cut property holds on every finite power with at least two coordinates. Symmetry of the statistic is unnecessary for this implication.
- [CubeIff.lean](CubeIff.lean) proves `Cube.pair_cuts_iff_statistic`. On two copies of the same probability space, the cut property is equivalent to the existence of a symmetric invariant statistic satisfying that diffuseness condition.
- [EquivariantThinning.lean](EquivariantThinning.lean) proves `EquivariantThinning.exact_pair_selection`. Under the symmetric statistic hypothesis, there is a maximum-coverage invariant orientation. A rule can return a singleton of subprobability law $t\nu$ or the empty set exactly for rates $0\le t\le 1-\tau$, where $\tau$ is the uncovered probability of such an orientation.

The last statement uses ordered pairs. For an asymmetric relation $C$, its two possible orders never overlap. The rule outputs the first point of the order in $C$ if it exists. This accounts for the factor two in `SingletonLaw`. The theorem does not assume a cut lemma. The construction proves it.

Conditional laws in the cut theorem are expressed by resampling a single coordinate with an independent copy. A test `Omits i` if it takes the same value on tuples agreeing outside coordinate $i$. [PaperCorollaries.lean](PaperCorollaries.lean) gives the closed-unit-interval statement of Theorem 3.1 in `Cube.unit_cut_theorem`. The more general formulation permits any real-valued code.

## Total variation

[TotalVariation.lean](TotalVariation.lean) defines total variation by the supremum over all measurable events. The quantity `TV.best` takes the infimum over deterministic equivariant thinnings. [Profile.lean](Profile.lean) proves the two finite-intensity estimates in Theorem 5.1 and the uniform bound with constant 9, valid for every action and every intensity in (0, 1]. The comparison does not assume (D). [PairProfile.lean](PairProfile.lean) also computes the exact two-point profile under (D).

[PriceOptimal.lean](PriceOptimal.lean) proves Theorem 5.2. `TV.price_attained` gives a minimum in the specified class. `TV.best_price` computes the infimum over all equivariant thinnings when the singleton count is nonexcess or the action is ergodic. [PaperCorollaries.lean](PaperCorollaries.lean) covers the case of nonexcess input mass at count two and the specializations to spheres and flat tori.

[SingletonPrice.lean](SingletonPrice.lean) proves Proposition 5.4 for every probability mass function and admissible singleton target. The construction uses an ordering with a prescribed membership pattern and a conditional two-point law off the retained set. [ThirdOrder.lean](ThirdOrder.lean) gives Theorem 5.5 with a fourth-order remainder bounded by the fourth power of the intensity for intensities up to 1/2.

[OscillationInterval.lean](OscillationInterval.lean) and [OscillationEndpoint.lean](OscillationEndpoint.lean) prove the cluster interval in Corollary 5.6 and the right-endpoint dichotomy. [SphereRealization.lean](SphereRealization.lean) proves all the realizations on one compact metric space, with a fixed continuous action of the rotation group and varying probabilities. [ThreeSpheres.lean](ThreeSpheres.lean) proves the two exact minima of Example 5.3.

## Labelled coordinate tori

[TorusBridge.lean](TorusBridge.lean) proves the four equivalences in Theorem 6.1. Start with the nonempty coordinate sets and positive normalized masses. Every geometric and probabilistic hypothesis is constructed from these inputs. [TorusPair.lean](TorusPair.lean) computes the exact pair profile for any disjointness graph. [TripleReduction.lean](TripleReduction.lean) constructs the deletion and the independent uniform variable on the space of configurations. [ProofStatus.md](ProofStatus.md) lists intermediate statements and examples.

## Labelled circles

[StarThreshold.lean](StarThreshold.lean) proves the partition criterion of Theorem 7.1 for the two-rotation action, together with the exact minimum over subset sums. [PartitionReduction.lean](PartitionReduction.lean), [ReductionLength.lean](ReductionLength.lean) and [RationalCertificate.lean](RationalCertificate.lean) verify the reduction from PARTITION, the encoding bounds and the certificate for rational inputs. [StarLimit.lean](StarLimit.lean) proves the normalized small-intensity limit.

[StarComplexityFull.lean](StarComplexityFull.lean) proves NP-completeness for general rational weights and for fixed aggregate masses $(4,2,3)/9$. `Tori.BinaryStar.star_both` uses existential second-order definability and ordered first-order reductions. `Tori.BinaryStar.representation` verifies that every admissible rational instance has a binary representation preserving all leaf weights and the universal thinning decision. The [partition criterion](ProofStatus.md#the-partition-criterion) describes the two input formats.

[IndependentCircles.lean](IndependentCircles.lean) proves Proposition 9.1. [CircleBands.lean](CircleBands.lean) proves the full equivalence and exact interval statement of Theorem 9.2. [SubsetChoice.lean](SubsetChoice.lean) and [SubsetDemands.lean](SubsetDemands.lean) prove Lemma 9.3. [ResidualRule.lean](ResidualRule.lean) proves both alternatives in Lemma 9.4. [Directions.lean](Directions.lean) proves Corollary 10.1. [EqualCircles.lean](EqualCircles.lean) proves the outer bound of Lemma 10.3. See [ProofStatus.md](ProofStatus.md) for the coverage of Sections 7–10.

[TargetProportions.lean](TargetProportions.lean) proves Theorem 10.2, including Lebesgue measurability, the limiting relative length in both regimes and the single interval above the transition. [InnerBlocks.lean](InnerBlocks.lean) proves Lemma 10.4 and [LargeReservation.lean](LargeReservation.lean) proves Lemma A.1. Both inclusions hold from 48 labels onwards for source intensities in (0, 1/16].

## Proof map

| Files | Main step |
|---|---|
| [IIDCloud](IIDCloud.md), [CloudRule](CloudRule.lean), [CloudPatch](CloudPatch.lean) | Counting sigma-field, measurable enumeration, label-independent descent to configurations, projections, and measurable gluing. |
| [CountTransport](CountTransport.lean), [ProcessLaw](ProcessLaw.lean) | Residual quantile coupling with exact infinite row and column sums, the bound in row two, and equality of the two measures after assembling the rows. |
| [Necessary](Necessary.lean), [PairRule](PairRule.lean) | An excess row cannot retain any positive mass of configurations. The pair upper bound gives the additional empty-output constraint. |
| [Fundamental](Fundamental.lean), [RelativeCuts](RelativeCuts.lean) | Almost surely distinct labelled array codes, a strict minimizing labelling, and all deletion marginals of the uniform variable inside its fundamental domain. |
| [OrderTiles](OrderTiles.lean), [ConditionalOrder](ConditionalOrder.lean), [OrderRows](OrderRows.lean) | Relative intervals of equal length specify the final permutation. Rescaling within each interval gives a separate uniform variable. The law is checked after all changes of labels. |
| [Unrestricted](Unrestricted.lean), [PoissonUniversal](PoissonUniversal.lean) | Real coding on an arbitrary standard Borel space, an unrestricted orientation, the Poisson tail comparison at the witness intensities, and the exact universality criterion. |
| [SphereAmbient](SphereAmbient.lean), [SphereAction](SphereAction.lean), [SphereCriteria](SphereCriteria.lean) | Nullity of inner-product levels, normalization and invariance of surface measure, extension of intrinsic sphere isometries to linear isometries, and explicit pair exchanges with the required determinant. |
| [BinaryLaw](BinaryLaw.lean), [PairProfile](PairProfile.lean), [ProfileComparison](ProfileComparison.lean), [SmallIntensity](SmallIntensity.lean), [Profile](Profile.lean) | Reference law, extension and restriction of pair rules, estimates by testing singleton events, explicit tails, and the uniform profile. |
| [PriceLower](PriceLower.lean), [PricePost](PricePost.lean), [PriceTransport](PriceTransport.lean) | Testing retained pairs together with the empty configuration, postprocessing ordered prefixes, and exact reassembly of the transported masses. |
| [PriceBalance](PriceBalance.lean), [PricePairs](PricePairs.lean), [PriceExact](PriceExact.lean), [PriceBase](PriceBase.lean), [PriceOptimal](PriceOptimal.lean) | A symmetric invariant slice of the blocked region, two compensating selection laws, constant singleton decisions, and the attaining rules. |
| [PatternOrder](PatternOrder.lean), [PriorityOrder](PriorityOrder.lean), [PriorityLaw](PriorityLaw.lean) | Order eligible points first while retaining the conditional uniform variable. |
| [ExteriorPair](ExteriorPair.lean), [ExteriorLaw](ExteriorLaw.lean), [SingletonRows](SingletonRows.lean) | Balance the orientation under the conditional exterior law. Choose from eligible points on higher rows. |
| [SingletonLower](SingletonLower.lean), [SingletonPrice](SingletonPrice.lean) | Test the retained region and its complement. Match both lower bounds with one rule for each fixed retained set. |
| [ThirdEstimate](ThirdEstimate.lean), [ThirdSupply](ThirdSupply.lean), [ThirdOrder](ThirdOrder.lean) | Control the lost supply by the square of the mass of the retained set and compare the Poisson target with the binary law. |
| [FiniteFlow](FiniteFlow.lean), [FlowCuts](FlowCuts.lean) | Finite transport, optimal total variation and exact cut criterion by quadratic minimization. |
| [Purification](Purification.lean) | Uniform local improvement implies an invariant binary solution. Adjacent midpoints of a maximizing sequence and Borel–Cantelli suffice. |
| [Rectangles](Rectangles.lean), [PairCuts](PairCuts.lean), [Diffuse](Diffuse.lean) | An independent proof for pairs by a four-corner perturbation and a quadratic exceptional set. |
| [PairBalance](PairBalance.lean), [PairSelection](PairSelection.lean) | Maximal orientation, balancing of the winning density, and restriction to any smaller rate. |
| [CubeMeasure](CubeMeasure.lean), [CubeWave](CubeWave.lean), [CubeGain](CubeGain.lean) | Coordinate swaps, iterated squaring of the box probability, and a single objective with a uniform gain on sets of positive mass. |
| [CubeCost](CubeCost.lean), [CubePair](CubePair.lean) | A polynomial that is nonzero at a distinguished pole, and a measurable code for the labelled pair array. |
| [CubeMarginals](CubeMarginals.lean), [CubeDigits](CubeDigits.lean), [CubeUniform](CubeUniform.lean), [CubeIff](CubeIff.lean) | Conditional section probabilities, a binary tree of cuts, the real uniform distribution including dyadic thresholds, and the two-coordinate converse. |

## Prescribed prime obstruction

[LateEndpoint.lean](LateEndpoint.lean) proves Theorem 8.1 on the specified union of equally weighted circles and one torus. [RepairLemma.lean](RepairLemma.lean) proves the finite repair lemma. [RareValue.lean](RareValue.lean) and [RareBand.lean](RareBand.lean) give the attained minimum in Theorem 8.3 and the exact feasible interval. [LateEndpoint.lean](LateEndpoint.lean) also proves the endpoint asymptotic with an explicit bound on the relative error.

## Reproduction

The package contains the project sources and dependency declarations. Start in the directory containing [lakefile.toml](lakefile.toml) with Git and Lean's toolchain manager available. The [toolchain file](lean-toolchain) selects Lean 4.37.1. Lake fetches [mathlib at 58f6e1ab](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) and [descriptive-complexity at 675b4309](https://github.com/PierreSenellart/descriptive-complexity/tree/675b4309f9e0f8c7ac6ac6c2c7a8b8c2f259449e). The upstream descriptive complexity library targets Lean 4.37.0. This project uses its sources with the root project's Lean 4.37.1 and pinned mathlib. The optional cache command fetches the mathlib dependencies of this project and the imported descriptive complexity proofs.

```sh
lake update
lake exe cache get Mathlib.Algebra.BigOperators.Finprod Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.Polynomial.Roots Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional Mathlib.Analysis.Normed.Group.Quotient Mathlib.Basic.Finite.Sigma Mathlib.Combinatorics.Hall.Finite Mathlib.Data.Finset.Max Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.Lattice Mathlib.Data.Set.Card Mathlib.Data.Set.Finite.Lemmas Mathlib.Logic.Equiv.Fin.Basic Mathlib.Logic.Equiv.Prod Mathlib.MeasureTheory.Constructions.HaarToSphere Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal Mathlib.MeasureTheory.Integral.DominatedConvergence Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic Mathlib.MeasureTheory.Integral.Pi Mathlib.MeasureTheory.Integral.Prod Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace Mathlib.MeasureTheory.Measure.SeparableMeasure Mathlib.ModelTheory.Complexity Mathlib.ModelTheory.Order Mathlib.ModelTheory.Semantics Mathlib.ModelTheory.Syntax Mathlib.Order.LiminfLimsup Mathlib.Order.PiLex Mathlib.Order.Prod.Lex.Basic Mathlib.Probability.ConditionalProbability Mathlib.Probability.Distributions.Poisson.Basic Mathlib.SetTheory.Cardinal.Finite Mathlib.Tactic.FieldSimp Mathlib.Tactic.FinCases Mathlib.Tactic.Linarith Mathlib.Tactic.LinearCombination Mathlib.Tactic.NormNum.Core Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.Ring.RingNF Mathlib.Topology.Bases Mathlib.Topology.Instances.Real.Lemmas Mathlib.Topology.MetricSpace.Pseudo.Defs Mathlib.Topology.Order.IntermediateValue
lake --wfail build
lake env lean Check.lean
```

[Check.lean](Check.lean) prints the axiom dependencies. A minimal independent audit can also be run by passing these lines to `lake env lean --stdin`.

```lean
module
import EquivariantThinning
#print axioms EquivariantThinning.Cube.invariant_cut_theorem
#print axioms EquivariantThinning.Cube.cuts_of_pair
#print axioms EquivariantThinning.Cube.pair_cuts_iff_statistic
#print axioms EquivariantThinning.Cube.cuts_iff_fair
#print axioms EquivariantThinning.exact_pair_selection
#print axioms EquivariantThinning.Ordering.conditional_order
#print axioms EquivariantThinning.thinning_necessary
#print axioms EquivariantThinning.thinning_iff_inequalities
#print axioms EquivariantThinning.universal_iff
#print axioms EquivariantThinning.Sphere.circle_isometries
#print axioms EquivariantThinning.Sphere.sphere_rotations
#print axioms EquivariantThinning.Sphere.sphere_isometries
#print axioms EquivariantThinning.Cube.unit_cut_theorem
#print axioms EquivariantThinning.Ordering.order_on_cloud
#print axioms EquivariantThinning.TV.third_order
#print axioms EquivariantThinning.Tori.Coordinates.bridge
#print axioms EquivariantThinning.Tori.BinaryStar.star_both
#print axioms EquivariantThinning.Tori.BinaryStar.representation
#print axioms EquivariantThinning.Tori.Late.Cycle.Density.late
#print axioms EquivariantThinning.Tori.Circles.bands
#print axioms EquivariantThinning.Tori.Circles.target_proportions
```

The clean build checked all 364 project modules plus [Check.lean](Check.lean). All 282 statements in the audit report only `[propext, Classical.choice, Quot.sound]`.

[StarComplexityWalk.lean](StarComplexityWalk.lean) adapts Pierre Senellart's binary summation clauses from `DescriptiveComplexity.Problems.Partition.Membership`. The [Apache 2.0 license](LICENSE-descriptive-complexity.txt) for this material is included.

## 与英文稿的对应

v5 的 16 个模块覆盖定理 3.1 的主要等价、条件 (D) 的蕴含及两点逆向、引理 4.2 的有序对表述。实数编码用绝对值后取 $1/(t+|z|)$，参数取另一个独立样本给出的 $1+|z|$，避免假定额外随机数。正文采用 $L^2$ 中点恒等式，Lean 采用相邻中点和 Borel–Cantelli。两者得到同一存在性命题。正式结论、用途与限制见上文。

原 v5 压缩包保留。当前工程涵盖英文稿中 20 项定理、命题和推论，逐条对应见 [ProofStatus.md](ProofStatus.md)。定理 2.1 的实现允许任意给定的保测可测等价族，因此包含正文中的群。给有序元组引入标签仅为构造中间步骤，最终映射直接定义在带计数 σ 代数的有限简单配置上。
