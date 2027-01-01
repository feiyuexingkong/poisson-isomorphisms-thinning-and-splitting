# Poisson splitting on locally compact groups

[PoissonSplittingGroups.lean](PoissonSplittingGroups.lean) imports the proof.
The main namespaces are `PoissonGroups` and `Homogeneous`. Begin with
[Window.lean](Window.lean) for the mathematical specification and
[ExactWindow.lean](ExactWindow.lean) for the complete symmetry statement.

## Verification

Use Lean 4.37.1 and the mathlib revision in [lakefile.toml](lakefile.toml).
From this directory run

```sh
lake update
lake exe cache get
lake --wfail build
lake env lean Check.lean
```

[Check.lean](Check.lean) prints the axioms of the declarations listed there.
[Verification.md](Verification.md) records the clean build and links
the individual axiom results. Each verified declaration depends only on `propext`, `Classical.choice`
and `Quot.sound`. Build caches and the local mathlib mirror are excluded.

## Main statements

The first column gives the 15 theorem, corollary and proposition labels
in version 3. Additional rows identify useful intermediate results.

| Paper | Lean statement | Mathematical content |
| --- | --- | --- |
| `thm:window` Bounded window | [bounded_window_split](Window.lean) | Both maps partition every locally finite simple configuration, intertwine left translation pointwise and have the prescribed Poisson marginals. For any set C the input on CH determines both outputs on C. |
| Remaining case of Wilkens' Question 2 | [wilkens_remaining](Window.lean) | If all compactly generated open subgroups are compact, the construction works at any pair of positive rates. [WindowSplit.radius](Window.lean) gives a deterministic radius for a compatible left-invariant metric. |
| Poisson laws | [Block.law_iff and Block.bounded_window_laws](WindowLaws.lean) | The process is constructed explicitly. Its law is characterized by independent counts in disjoint bounded Borel sets. Both rules preserve the corresponding probability measures. |
| `thm:compact` Compact-space theorem | [compact_theorem](CompactTheorem.lean) | A single invariant statistic of arity m, conditionally diffuse in each coordinate, suffices. The theorem includes the cutoff and the strict conditional retention bound. |
| `thm:exact` Full symmetry | [Block.exact_window and Block.exact_translations](ExactWindow.lean) | Each output separately has exactly the prescribed wreath-product symmetry group among Haar-preserving Borel automorphisms modulo null sets. Each transformation may have its own exceptional null set. |
| `thm:affine` Affine classification | [Affine.affine](AffineClassification.lean) | All four assertions are equivalent for every Haar-preserving linear subgroup in positive dimension. Intensity is defined by expected counts on bounded Borel sets. |
| Noncompact closure | [Affine.collapse](AffineCollapse.lean) | Any equivariant measurable thinning is almost surely the identity or almost surely empty. The exceptional set may depend on the transformation. |
| `thm:padic` Affine isometries on balls | [Affine.padic and Affine.padic_obstruction](BallSymmetries.lean) | Balls support the full wreath product with the affine linear isometries. Equivariance under all metric isometries is impossible. |
| `thm:padic` Isometry obstruction | [Local.no_full_isometry_split](IsometryObstruction.lean) | Full isometry equivariance is impossible on a proper nondiscrete ultrametric normed additive abelian group. |
| `thm:sharp` Prediction bounds | [Marked.lower_finite](FinitePrediction.lean) and [Marked.WindowLaw.lower_bounds](Prediction.lean) | All three lower bounds hold for the infimum over measurable predictors in every finite positive volume Borel window, including unbounded sets. The first theorem takes rates and the second takes window means. |
| Simultaneous prediction in a hierarchy | [Binary.translations](SeedCharts.lean), [Binary.equivariant_hierarchy](SeedSymmetry.lean) and [Binary.MarkedHierarchy.exact](FieldSharp.lean) | A single deterministic pair of marked rules attains all three errors on every cell in a countably infinite hierarchy of independent finite blocks. Each marked marginal has the full product law. Actions preserving the hierarchy and the frame coordinates commute with the rules on all inputs. |
| `thm:sharp` Sharp prediction on groups | [Tower.sharp and Tower.sharp_remaining](SharpTranslations.lean), [Tower.Sharp](TowerSharp.lean) | On every coset of every level one finitary marked factor attains all three prediction bounds. Its unmarked partition uses only the base cosets. |
| `thm:sharp` Affine marked prediction | [Affine.sharp](AffineSharp.lean) | The same conclusion holds with any compact linear group preserving the entire tower under the two base volume inequalities in the theorem. |
| `cor:codetail` Error for one base coset | [Tower.codetail](CodingTail.lean) and [Tower.no_local_mark](NoLocalMark.lean) | The infimum over all measurable predictors and equivariant marked splittings has the stated exponential order on every level. No predictor on a compact window is exact almost surely for the marked output on a fixed compact target with nonempty interior. |
| `thm:three` Three colors | [Three.marked_split](ThreeSplit.lean) | For every positive triple of rates and all sufficiently large common scale factors, a deterministic partition has one unmarked and two individually marked Poisson marginals, with pointwise equivariance. |
| `cor:many` Single-window extension | [Three.group](ThreeWindow.lean) and [Labels.many](ManyColors.lean) | On groups with arbitrarily large compact open subgroups, the two marked classes can each be subdivided into any finite or countable nonempty list of positive summable rates. Every finite subfamily within a class has the full product law. |
| `thm:three` Impossibility of marking all colors | [Marked.all_marked_impossible](Prediction.lean) | In a finite block a deterministic partition cannot give every color independent diffuse marks in its own marginal. |
| `prop:finite-motion` Motion of finite measure | [Config.finite_motion](FiniteMotion.lean) | A transformation moving a set of finite positive measure distinguishes rates, even for factors in both directions. |
| `cor:all` All nondiscrete noncompact groups | [wilkens_all](AllGroups.lean) | On every second countable locally compact Hausdorff group under these hypotheses, there is a deterministic equivariant splitting at any two positive rates. Almost surely each compact output window is determined by the input in a compact set. |
| Reservoir | [reservoir](Reservoir.lean) | At arbitrary fixed radius a local equivariant rule supplies infinitely many separated framed balls. Given the exterior, their configurations in the frames are independent copies of the restricted Poisson process. |
| `thm:homogeneous` Marked splitting on a homogeneous space | [homogeneous](HomogeneousPair.lean) and [Triples.marked](TranslationFrames.lean) | Under the finite frame assumption the two deterministic marked maps partition every configuration. Both have the required Poisson laws and admit a joint coding radius with the volume tail bound. Ordered triples give the frame for left translations on any such metrized group. |
| `cor:independent` All but one independent | [independent_partition](IndependentPartition.lean) | For positive summable rates, the outputs other than the designated one have the joint product law on every finite list of distinct indices, including their marks. One coding radius suffices for the whole finite or countable partition. |
| `thm:iso` Homogeneous isomorphisms | [iso](HomogeneousIso.lean) | For a fixed extra intensity the same two maps are mutually inverse and measure preserving at every positive input intensity. A second pair changes one fixed intensity to another. On geodesic spaces both directions of both pairs are finitary with the claimed volume tails. |
| `cor:riemannian` Homogeneous manifolds | [riemannian_connected](ConnectedRiemannian.lean), [riemannian](Riemannian.lean) | The full isometry group admits both constructions with the geodesic coding bounds, for intrinsic Riemannian distance and the normalized metric volume. |
| `cor:riemannian` Real hyperbolic spaces | [hyperbolic](RealHyperbolic.lean) | The positive Lorentz hyperboloid realizes the same conclusions in every dimension n ≥ 1. |

## Construction and proof choices

* [FiniteDecisions](FiniteDecisions.lean) contains the original
  `EquivariantThinning.Cube.finite_decisions` proof. [Subtuples](Subtuples.lean)
  lifts one m-point statistic to larger samples and
  [GroupCode](GroupCode.lean) constructs translation codes directly.
  [OrderChart](OrderChart.lean) and [OrbitPurification](OrbitPurification.lean)
  remove dependence on the input labeling.
* [AdjustedPlan](AdjustedPlan.lean) proves the count-table estimates for
  arbitrary m. [CountTable](CountTable.lean) also gives a separate
  construction for the translation cutoff of two. [Endpoint](Endpoint.lean),
  [LayerSequence](LayerSequence.lean) and [Regroup](Regroup.lean) control the
  signed density corrections and regroup the absolutely convergent series.
  [CompactSplit](CompactSplit.lean) assembles the rules on unordered samples.
* [GroupConfigurations](GroupConfigurations.lean) uses locally finite sets
  and avoidance events. [CountWindows](CountWindows.lean) and
  [PoissonCounts](PoissonCounts.lean) identify the counting sigma-field and
  prove the equivalence of the avoidance and independent-counts definitions.
  [FiniteWindows](FiniteWindows.lean) extends the restriction formula
  to Borel windows of arbitrary shape and finite positive volume.
  [PoissonExistence](PoissonExistence.lean) assembles an independent field
  indexed by cosets. [LargeBlocks](LargeBlocks.lean) and
  [Exhaustion](Exhaustion.lean) give arbitrarily large compact open
  subgroups and increasing exhaustions in the remaining case.
* The symmetry proof uses one bounded, centered, injective observable
  with an asymmetric range. [OrbitMoments](OrbitMoments.lean) averages
  its tensor powers over the group. [CodedSplit](CodedSplit.lean)
  inserts opposite perturbations in two columns. [Detection](Detection.lean)
  recovers each statistic almost surely by testing rational upper level sets.
  [RigidSplit](RigidSplit.lean) identifies the group element by comparing
  high even moments of correlations and proving rigidity in the equality case.
* [NoMixing](NoMixing.lean) empties the preimage of one destination outside
  the source block. [PieceRigidity](PieceRigidity.lean) tests two labels on
  the first stratum above the cutoff to rule out proper subdivisions.
  [BlockPermutation](BlockPermutation.lean) obtains a permutation modulo
  null sets. [WreathGroup](WreathGroup.lean) proves both directions after
  restricting the point map to individual blocks.

* [AffinePosition](AffinePosition.lean) proves Haar-nullity of proper affine
  subspaces and general position. [CompactOrbits](CompactOrbits.lean) encodes
  compact tuple orbits by the basis sets they meet. Frames determine the
  acting element and give conditional diffuseness. Invariant compact open
  blocks from [InvariantBlock](InvariantBlock.lean) support the construction
  in [AffinePositive](AffinePositive.lean).
* [InsertPoint](InsertPoint.lean) proves the measure identity for inserting
  one point into an empty window. [PointTransfer](PointTransfer.lean) applies
  it on a countable basis of isolating windows to obtain the null-set
  transfer in both directions. [RootedDecision](RootedDecision.lean) removes
  the root location by Fubini. [OperatorEscape](OperatorEscape.lean) and
  [EscapingActions](EscapingActions.lean) prove the zero-one law by testing
  avoidance events under escaping linear transformations.
* The affine statements use the multiplicative type synonym of the additive
  vector space to share the group construction. Invertible maps are units
  of the continuous endomorphism algebra with its operator topology. The
  hypotheses use Haar preservation directly and permit any normalization.

* [SpareUniform](SpareUniform.lean) extracts an invariant uniform seed from
  each actual decision cell. [ThreeAxis](ThreeAxis.lean) and
  [ThreeMoves](ThreeMoves.lean) preserve the three coordinate projections
  and the sum projection. [ThreeFunds](ThreeFunds.lean) compares powers of
  the common scale and gives positivity for every sufficiently large scale.
  [FlatDecision](FlatDecision.lean) supplies independent uniform marks to
  each proper list of positions. The mark law is normalized Lebesgue
  measure on the open unit interval, represented as a measure on the reals.
* [RunMarks](RunMarks.lean) and [LiftMarks](LiftMarks.lean) pass to group
  configurations, including local finiteness over compact sets of positions.
  [LabelDraw](LabelDraw.lean) transforms one mark into a label and a fresh
  independent mark. [LabelLaw](LabelLaw.lean) proves independence through
  disjoint preimages of marked windows. The bisection and kernel-code
  modules are shared, pinned source copies from the companion studies.

* [SeedBlock](SeedBlock.lean) and [SeedFieldLaw](SeedFieldLaw.lean) give
  the joint replacement argument for all base sites. A large active
  block reveals a frame after an omitted coordinate. A small active
  block supplies its hidden sample. [HiddenPercentile](HiddenPercentile.lean)
  extracts a uniform from that sample in the first available large frame.
  Independent tags on active blocks choose the donor. A separate minimum
  over visible labels supplies the frame for ranking positions.
* [SeedLocal](SeedLocal.lean) shows that a mixed cell answers all requests.
  [SeedFinitary](SeedFinitary.lean) proves almost sure finite determination
  simultaneously for all finite families of base blocks.
  [FieldOptimal](FieldOptimal.lean) compares the predictor obtained by
  extending the observed cell with empty blocks to every measurable
  predictor. [SeedCharts](SeedCharts.lean) provides the translation frames
  for disjoint injective charts and verifies compatibility with left
  translation. In this representation rates are base-block means.

* [MarkedFieldLaw](MarkedFieldLaw.lean) proves the independent law of
  the base field and the full Poisson law of its marked reassembly.
  [MarkedAnswers](MarkedAnswers.lean) verifies that filling the complement
  of the observation with an empty configuration succeeds whenever the
  other color is present, and also on empty input.
  [AffineKeys](AffineKeys.lean) appends a candidate to a spanning tuple
  in the frame block's coordinates. [AffineMotion](AffineMotion.lean)
  proves covariance of these coordinates for all base representatives.

* [Portion](Portion.lean) rules out successful prediction of even one
  nonempty part of a marked cloud from its positions. [FixedSite](FixedSite.lean)
  uses the tangent inequality for the exponential to bound occupancy
  given an arbitrary event of prescribed probability.
  [EventTransfer](EventTransfer.lean) uses translation equivariance to
  compare the joint events for different base sites.

## Homogeneous spaces

* [FiniteFrames](FiniteFrames.lean) models the action by a family of
  measure-preserving isometries. The frame hypothesis includes Borel
  evaluation in both directions, equivariance and positive measure
  for ordered realizations of the finite sets in a bounded region.
  [MetricCounts](MetricCounts.lean) identifies the two configuration
  conventions used in the group and the metric-space proofs.

* [AnchorStability](AnchorStability.lean) proves invariance under
  simultaneous changes to the interiors of the selected balls.
  [ProtectedLaw](ProtectedLaw.lean) resamples a moving region inside
  a fixed buffered window by an exact section calculation.
  [ProtectedFamily](ProtectedFamily.lean) iterates the calculation
  on finite cylinder events to obtain the entire conditional product law.
  [Activity](Activity.lean) bounds distances to usable balls by packing
  independent tests and [NoLabelTies](NoLabelTies.lean) uses the
  one-point Mecke identity to exclude ties of their labels.

* [BallActivation](BallActivation.lean) constructs a common active event
  and spare seed for both colors. [ScoreLaw](ScoreLaw.lean) assigns tapes
  to exterior points in the frame of a nearest active anchor. At an anchor,
  a separate tape marks that side's points in the associated ball.
  [OutputLaw](OutputLaw.lean) proves the marginal laws by testing void
  probabilities against independent marking. [MarkedRadius](MarkedRadius.lean)
  and [SiteRadius](SiteRadius.lean) give the radius bound against arbitrary
  alternative inputs agreeing in the required ball.

* [OrderedTriples](OrderedTriples.lean) chooses a canonical ordering
  by comparing the matrices of left differences. For the general group
  theorem [DyadicBasis](DyadicBasis.lean) uses compact symmetric
  neighborhoods indexed by integers. [DyadicWords](DyadicWords.lean)
  controls the product of any word by its total dyadic cost.
  [ProperMetric](ProperMetric.lean) constructs the compatible proper
  left-invariant metric. [EraseMarks](EraseMarks.lean) and
  [AllGroups](AllGroups.lean) transport the laws and finitary property
  to the original group formulation. No published splitting theorem
  or metrization theorem is an additional axiom.

## Isomorphisms

* [MetricPoisson](MetricPoisson.lean) constructs the Poisson laws
  by assembling independent clouds on shells. [CompleteRecord](CompleteRecord.lean)
  separates configurations by the exterior and observations in the selected
  balls. [CloudRefresh](CloudRefresh.lean) proves that replacing the unique
  point in every singleton ball by a fresh independent sample preserves
  the original Poisson law.
* [PackObservation](PackObservation.lean) and [PackCells](PackCells.lean)
  use the framed observation law to encode a fresh seed and all points in
  a cell. The source intensity does not enter this code. [CellUnion](CellUnion.lean)
  proves that even unbounded cells give a locally finite union.
  [ProductLaw](ProductLaw.lean) identifies the laws in both directions.
  [ProductMotion](ProductMotion.lean) establishes pointwise equivariance.
* [GeodesicVolume](GeodesicVolume.lean) bounds the size of a unit net
  in the ball of radius 20t by a fixed power of the volume ratio at t/6.
  [Coverage](Coverage.lean) converts the empty-site estimate to a coverage
  test. [CertifiedCells](CertifiedCells.lean) bounds all relevant cells
  using intermediate points on geodesics, including for arbitrary inputs
  agreeing on the certified window. [ProductRadii](ProductRadii.lean)
  uses two coverage tests for the composition at fixed intensities.
  [Reliable](Reliable.lean) gives simultaneous locality for all bounded
  windows and a measurable coding radius for the unit ball.

## Riemannian manifolds and hyperbolic space

The metric definition of Riemannian volume is normalized Hausdorff
measure in the dimension of the manifold. [MetricVolume](MetricVolume.lean)
uses the Haar normalization factor in real Euclidean space and proves
`euclidean_volume`, equality with Lebesgue measure. The local chart
estimates imply local finiteness and positivity on each open ball.
Isometry invariance follows from the Hausdorff construction.

* [ConnectedRiemannian](ConnectedRiemannian.lean) takes a connected
  noncompact smooth manifold with its intrinsic extended distance in
  Mathlib's `IsRiemannianManifold` class. Connectedness gives finiteness
  of the distance. [Riemannian](Riemannian.lean) also gives the result
  for a finite distance with a continuous metric tensor in a C¹ atlas.
  `FullConclusions` includes properness, exact geodesic interpolation,
  existence of Poisson laws, marked splitting and both isomorphisms.
  The acting set consists of every isometric equivalence of the space.
* [PathStep](PathStep.lean) cuts a nearly shortest path at a
  prescribed distance from its starting point. Compactness of one small ball
  propagates to every closed bounded ball by transitivity and finite
  covers. Minimizing the remaining distance on a sphere gives an exact
  intermediate point. [PathBounds](PathBounds.lean) integrates derivative
  bounds along short paths inside a larger ball. [TangentCoordinates](TangentCoordinates.lean)
  and [TangentModel](TangentModel.lean) apply these bounds to the chart
  normalized at the tangent fibre and its inverse.
* The formal proof gives a separate metric argument for finite frames.
  [NearEuclidean](NearEuclidean.lean) proves that a small nonzero
  displacement grows by a factor of at least 3/2, either for the square
  of the isometry or at a nearby point. [RigidNets](RigidNets.lean)
  deduces pointwise identity on a smaller ball for a family closed
  under squaring with uniformly small displacements. Midpoint estimates
  propagate this identity along geodesics. A perturbed finite net
  therefore gives a nonempty open family with trivial pointwise stabilizer.
  Its size need not equal the size used in the manuscript's proof.
* [RigidOrder](RigidOrder.lean) separates different orderings by open
  conditions on distances. [TupleOrbits](TupleOrbits.lean) uses
  compactness in the pointwise topology for isometries and inverses
  with bounded displacement of the origin. [CanonicalCluster](CanonicalCluster.lean)
  constructs a Borel representative of each normalized orbit.
  [RigidTransport](RigidTransport.lean) and [FullFrames](FullFrames.lean)
  obtain joint Borel evaluation in both directions and pass to unordered
  configurations.
* [LorentzSheet](LorentzSheet.lean) constructs the upper sheet of the
  unit hyperboloid in spatial coordinates with its time coordinate fixed
  by the unit Lorentz norm. [HyperbolicDistance](HyperbolicDistance.lean)
  proves the distance formula and transitivity by Lorentz boosts.
  [HyperbolicRays](HyperbolicRays.lean) supplies exact geodesics,
  compactness of closed balls and noncompactness of the whole space.
  [RealHyperbolic](RealHyperbolic.lean) gives the metric chart estimate
  and applies the result in every positive dimension.

## Source history

The original finite-decision proof and its contemporaneous documentation
remain in the manuscript's v3 source archive. The current Lean package
is independent of that archive and of the companion projects.
