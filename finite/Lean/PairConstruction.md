# Splitting inputs of size two or three

[PairTheorem.lean](PairTheorem.lean) proves the full statement of Proposition `prop:pair` in `Pairs.pair_result`. All laws are defined on unordered finite sets over an arbitrary diffuse standard Borel probability space. The proof uses total variation in the convention $\sup_U |\mu(U)-\nu(U)|$ over measurable events.

## Lower bound and equality for integer ratios

The output counts force the whole-pair event $E$ to have probability $\rho=(2p-1)/p$. They force the first output from a triple to be a pair almost surely. Goodman's triangle inequality applied to $E$ gives the lower bound by testing whether the first output has two points and would be kept whole under the same splitting function. See `Pairs.Graph.goodman` and `Pairs.tv_lower`.

With $k$ equiprobable colors and $E$ the event of different colors, write $L$ for the same-color indicator. The probability of choosing pair $xy$ on a triple $xyz$ is one third of $1+2L_{xy}-L_{xz}-L_{yz}$. The selected pair on a triple has density $1+2\rho-2\mathbf1_E$ relative to an independent pair. The singleton has its target law by symmetry. The signed error on a measurable event $U$ for the first output equals
$$
(3p-2)(\nu_2(E\cap U)-\rho\nu_2(U)).
$$
The absolute value is bounded by $(3p-2)\rho(1-\rho)$, which is the required bound when $p=k/(k+1)$. The endpoint rule attains the bound on $E$.

## A single test for the entire sufficient interval

Here is the construction used in Lean. It replaces the auxiliary binary labels in the manuscript with a correction using the overlap of two sections. Let $s=1-2\rho\in[0,1]$. Give each point an equiprobable binary color and an independent uniform coordinate. Write $T_{xy}=1$ if the colors differ and the sum of the two coordinates modulo one lies in $[0,s)$, and put $T_{xy}=0$ otherwise. The allowed event $E^c$ consists of all same-color pairs and the pairs with $T_{xy}=1$.

The degree of $T$ is $s/2$ at every point. Define
$$
J_{xy}=2\int T_{xz}T_{yz}\,d\nu(z),
\qquad c=\frac4{(1+s)(2-s)}\le 2 .
$$
The overlap vanishes across colors. For same-color pairs its range lies in $[\max(0,2s-1),s]$, an interval of length at most $1/2$. Its integral over $y$ is $s^2/2$ by Fubini.

On a triple choose $xy$ with probability $W_{xy,z}/3$. Use the following weights.

* On a monochromatic triple use $1-c(J_{xy}-(J_{xz}+J_{yz})/2)$.
* If $x,y$ have the same color and $z$ has the other color use $3-c(T_{xz}+T_{yz}-T_{xz}T_{yz})$.
* Across colors use $cT_{xy}(1-(T_{xz}+T_{yz})/2)$.

These weights are nonnegative and sum to three over the three pairs. Their conditional mean over $z$ is $cT_{xy}(1-s/2)$ across colors and $2-cs(1-s/2)$ within colors. Both expressions equal $2\mathbf1_{E^c}/(1+s)$. Thus the selected pair is uniform on the allowed event. The remaining singleton is uniform by the weight sum, symmetry and regularity. The same regularity gives uniform singletons for a randomly ordered allowed pair on two-point input. The measurable deterministic choices are obtained by orbit purification, preserving the two output laws. See [BinaryWeight.lean](BinaryWeight.lean), [BinaryAverage.lean](BinaryAverage.lean) and [PairTheorem.lean](PairTheorem.lean).
