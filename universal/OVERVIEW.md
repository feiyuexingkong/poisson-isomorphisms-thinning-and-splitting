# Source-universal Poisson isomorphisms

Suppose a point configuration on the line comes from a homogeneous Poisson process of rate 1 or 2. You have one deterministic rule. It must turn either input into a process of rate 3. On each bounded interval the rule may inspect a finite neighbourhood, chosen from the data. It must commute with translations and reflections.

Now give a decoder the output and tell it which rate generated the input. Can it recover the **very same points**?

**Yes, if the decoder may read the whole output. No, if the decoder too must finish after inspecting a finite window.** The forward construction works simultaneously for every positive input rate, in every positive dimension. The obstruction to local decoding needs only two rates.

[Manuscript (v2)](../papers/02-source-universal-poisson-isomorphisms.pdf) · [Joint Lean statement](Lean/SharpRain.lean) · [Obstruction](Lean/Euclidean.lean) · [Lean sources and build instructions](Lean/README.md)

## How a local rule can lose the rate and keep the points

Write $P_r$ for the law on $\mathbb R^d$ with intensity measure $r\,dx$. The rate $r$ is constant across space. On the whole space one can read the rate from the limiting empirical density. On every bounded window the laws at different positive rates are mutually absolutely continuous. No almost surely finite inspection can reliably tell these rates apart.

The problem goes back to a [question on Bernoulli sources](https://arxiv.org/pdf/math/0502484#page=31). [Soo and Wilkens, Question 1 in §4.4](https://arxiv.org/pdf/1805.04600#page=26), asked for a single Poisson map for two given source rates. Their [product isomorphism](https://arxiv.org/pdf/1805.04600#page=3) already makes a new independent Poisson process while retaining an input-rate component. [Holroyd, Lyons and Soo, Theorem 2](https://arxiv.org/pdf/0908.3409#page=2), obtained a common factor with a fixed target law. The issue here is retaining a way back to each individual sample after the target law has become independent of the source rate.

The elementary fact behind the construction is that two independent Poisson counts of means $r u$ and $r v$, given their sum $n$, split according to a binomial law with parameters $n$ and $u/(u+v)$. The rate disappears from the conditional distribution. Encode such allocations reversibly in a hierarchy of cells. To recover a small cell, initialize the count of a large ancestor at the integer part of its expected count and replay the stored allocations. The coupling controls the probability that the error at the ancestor reaches the small cell.

## What is proved

For each fixed target rate $s>0$ there is a single Borel map $F_s$, equivariant under Euclidean isometries modulo null sets, with $(F_s)_*P_r=P_s$ for every $r>0$. At each source the output on the unit ball is determined by an almost surely finite input window, even under arbitrary changes outside it. The inverse $G(r,y)$ is jointly Borel and recovers the sample almost surely for each $r$.

* **Local decoding fails for every such rule.** Already for two distinct sources sent to the same law by a common finitary factor, neither source admits a finitary inverse. In the all-rate setting, even after conditioning on any bounded output window, the input count on a bounded set of positive volume has positive conditional probability of being zero and of exceeding any prescribed integer.
* **The forward cost is sharp for the constructed rule.** Write $L_r(R)$ for the smallest error probability, understood as an infimum over Borel predictors of the entire unit-ball output from input within radius $R$. For sufficiently large $R$ and a sufficient window $W$, the same construction satisfies

  $$
  c_r R^{-d}\ \le\ L_r(R)\ \le\ P_r(W>R)\ \le\ C_r R^{-d}.
  $$

  Constants may also depend on $s$ and $d$. The bound survives changes to the map on a null set. The optimum over other constructions remains open here.

* **A single output carries a space-time Poisson process.** Factor the construction as $X^0\xrightarrow{\Psi_s}(X,Y)\xrightarrow{A_s}Y'$, where $(X,Y)$ has law $P_r\otimes P_s$. From $Y'$ alone we read a Poisson process of intensity $dx\,dt$. Its projection up to any fixed time $r>0$ recovers the intermediate $X$ almost surely at that rate. These projections are nested with independent increments. Recovering the original $X^0$ also uses the inverse of $\Psi_s$. We make no nesting claim about those original inputs.

## Routes through the proof

| Question | Mathematical argument | Lean entry |
|---|---|---|
| Why must an inverse look arbitrarily far? | [Local equivalence](obstruction.tex) | [Euclidean](Lean/Euclidean.lean) |
| How do the records recover counts? | [Allocations](hierarchy.tex) and [calibration](coupling.tex) | [PathRecovery](Lean/PathRecovery.lean) |
| What supplies the geometry? | [Sites and frames](geometry.tex) | [CommonFinitary](Lean/CommonFinitary.lean) |
| Why does this map cost that much? | [Upper and lower bounds](radius.tex) | [Sharp](Lean/Sharp.lean) |
| Are all conclusions realized together? | [Coupling](inverse.tex) | [SharpRain](Lean/SharpRain.lean) |

The paper and the Lean development use different arguments in places. For example, [the formal coupling](Lean/TreeIncrement.lean) splices independent continuations of records. [Check.lean](Lean/Check.lean) lists the declarations for the axiom audit.
