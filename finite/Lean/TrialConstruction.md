# Deterministic realization of a general table

The proof uses the costs and the success constraints in the manuscript. It changes the construction of the candidate test and the method of selecting roles. Neither change requires extra slack.

## Statement map

* [CountMixture.lean](CountMixture.lean) defines the measure $\sum_n p_n \nu_n$ on finite clouds. Here $\nu_n$ is the distribution of an unordered sample of $n$ iid points. The nonnegative weights need only be summable. The predicate `Realizes` includes a measurable partition on every input, equality of each pushforward measure and the exact mass of every count pair.
* [TrialTable.lean](TrialTable.lean) gives the hypotheses in `TableLaw`, `Credits` and `Plan`. Extend the proper cell success arrays by zero on the axes. The mass required of a nonpartial index is zero. Nonnegativity then forces every corresponding success to vanish. The singleton rule and the diagonal of size one do the same at index one. The capacity constraint uses the full range $m_i=\lfloor(i+1)/2\rfloor$.
* [TrialJoint.lean](TrialJoint.lean) proves `FinitePoissonSplitting.Roles.trial` under exactly these constraints. [TrialCost.lean](TrialCost.lean) proves the proportional choice of success masses, the displayed upper bound on a partial price and the corollary `FinitePoissonSplitting.Roles.realization`. The condition $p_i\le q_i$ on a partial row ensures the denominator is strictly positive. The same holds for columns. All results apply on an arbitrary diffuse standard Borel probability space.

## Independent streams and tags

[SeedCode.lean](SeedCode.lean) and [SeedSelect.lean](SeedSelect.lean) encode each point as a countable product of uniforms, with an inverse almost everywhere. One uniform serves as a tag. For every measurable choice of a point and a stream determined by the tags, replacing the specified entry by an independent copy preserves the full joint law. The proof starts with fixed indices and uses disjoint measurable fibers of the selector. [SeedRefresh.lean](SeedRefresh.lean) and [SeedScan.lean](SeedScan.lean) turn this into a conditional integral identity, using periodic integration over one period.

For tags $t_1,\ldots,t_i$ use the integer
$$
 d=\sum_{j,k}\left\lceil1/|t_j-t_k|\right\rceil
$$
with diagonal terms taken as zero. The symmetric key is $(i,d,\lfloor d\sum_j t_j\rfloor)$. Two different omissions from $i+1$ active points with the same key must be adjacent in tag order. Indeed their tag difference has absolute value less than $1/d$, while any two distinct retained tags have separation at least $1/d$. This is [KeyCode.lean](KeyCode.lean). All tag ties are null.

## Choosing the candidates

Write $R$ for cyclic advance in the sorted tag order. Let $C_h$ indicate that the candidate omitting active position $h$ hits the unavailable endpoint. For $k=m_i$ define
$$
 F_{j,b}(h)=\prod_{s=0}^{j-1} C_{R^{b+2s}h}.
$$
Every product of length at most $k$ uses distinct keys by [KeyCycle.lean](KeyCycle.lean). The success weight of the candidate omitting $h$ and the failure weight associated with $h$ are
$$
 (1-C_h)\sum_{j<k} F_{j,2}(h),\qquad F_{k,1}(h).
$$
Over all labellings, the sum of their averages is one. To see this, use $C_hF_{j,2}(h)=F_{j+1,0}(h)$ and reindex each sum over $h$ by cyclic shifts. The terms telescope. [Inspect.lean](Inspect.lean) and [InspectOrbit.lean](InspectOrbit.lean) prove this identity even when success and failure use different fixed positions.

Each competitor in a success term contains the point omitted by the proposed recipient. Its stream can therefore be refreshed while the proposed set stays fixed. The recipient sees density $(1-\rho^k)(1-C_h)/(1-\rho)$, and the complementary output sees constant mass $1-\rho^k$. On a failure branch each tested set contains $h$, since $1,3,\ldots,2k-1$ all lie strictly between zero and $i+1$. Put one active point on each side and two on at least one side. Use the marked point $h$ on a side holding just one active point. Each tested set then meets both sides. The failure mass seen by either side is $\rho^k$. See [InspectMean.lean](InspectMean.lean), [InspectGain.lean](InspectGain.lean), [InspectPorts.lean](InspectPorts.lean) and [Ticket.lean](Ticket.lean).

## Realization and cancellation

[Book.lean](Book.lean) and [MixLaw.lean](MixLaw.lean) redistribute unused mass and failures in the prescribed residual proportions. A zero denominator is handled separately. [TrialLayer.lean](TrialLayer.lean) inserts the size-$n$ endpoints using one separate test and scales the proper masses by the inverse probability of the proper branch. [GateEvents.lean](GateEvents.lean) uses finite orbit purification with support preservation. The full-output decisions are the specified test events almost surely. Proper-output tests omit a point and retain their exact integrals.

[LayerRoles.lean](LayerRoles.lean) gives the signed position discrepancy on a single layer. For any configuration event, the excess from a successful row is a fixed scalar times its success mass. Summing over the row cancels the full-input discrepancy. The same holds in each column. [TrialCancel.lean](TrialCancel.lean) justifies the regrouping by absolute summability. Finally the cardinality tests in [TrialJoint.lean](TrialJoint.lean) recover every joint count cell, including endpoints and the empty input.

Three modules are local copies of the coding argument from the companion project `同一映射的泊松同构/Lean`. Their SHA-256 digests are in [SharedModules.sha256](SharedModules.sha256).
