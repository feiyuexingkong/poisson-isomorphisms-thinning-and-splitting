# Analytic constructions for the exact diagonal classification

The Lean proof uses explicit infinite count tables and ordinary real inequalities. It leaves the original manuscript and the arithmetic certificates unchanged. Its two diagonal constructions replace the linear systems in the sections on equal intensities. They give measurable deterministic partitions on every diffuse standard Borel probability space.

All declarations below are in the namespace `FinitePoissonSplitting`. The main entries are `diagonal_interval`, `diagonal_exact_maps` and `diagonal_diffuse_iff` in [DiagonalIff.lean](DiagonalIff.lean). The law on unordered clouds is the mixture of independent samples with Poisson weights, and the two output maps partition every input. The two output processes need not be independent.

## Common construction

Multiply masses by $e^{a+b}$. Put $w_i(a)=a^i/i!$ and $P_i=w_i(a+b)$. A count table has row sums $e^b w_i(a)$, column sums $e^a w_j(b)$ and antidiagonal sums $P_{i+j}$. Start from $w_i(a)w_j(b)$ and adjust the first three columns of each row by

$$
(H_{i+1}-H_i,\ H_i-H_{i+2},\ H_{i+2}-H_{i+1}).
$$

Here $H_i$ equals the exponential tail from $i$ above a cutoff, and zero below it. Adjust the first three rows in the same way with the other intensity. The adjustment has zero row, column and antidiagonal sums. The diagonal constructions below use $a=b=c$.

For each input size we specify nonnegative choice weights on orderings and complementary output sizes. Their averages over orderings sum to $P_n$ pointwise. [TrialLaw.lean](TrialLaw.lean) converts them into a deterministic permutation-invariant decision by the orbit purification theorem. Every test of a proper output omits an input coordinate and therefore retains the stated weighted integral. The whole-input events are treated separately. In particular, a full endpoint of mass $u$ in a layer of total mass $P$ has an indicator of mean $u/P$ against every statistic omitting any one input coordinate. If its event is $E$, write

$$
d_E(U)=\mathbb E[1_E 1_{\{\mathrm{sample}\in U\}}]-(u/P)\nu_n(U).
$$

The contribution of this endpoint beyond the ordinary count-table law is $P d_E(U)$. A later candidate trial of weight $s$ that accepts exactly on $E^c$ contributes $-s d_E(U)$ to the appropriate side. On failure the tested coordinates are placed at opposite ends of an ordering, so every proper split hides one from each output. Averaging over permutations preserves the total weight after this relocation. [TrialMask.lean](TrialMask.lean), [TrialWeights.lean](TrialWeights.lean), [TrialIntegral.lean](TrialIntegral.lean) and [TrialOutput.lean](TrialOutput.lean) prove these identities.

## Upper interval

For $\log 8\le c\le 3$ the cutoff is $i>c$. Write $x=w_2(c), z=w_3(c), w=w_4(c), v=e^c-1, u=v-2c$, $t=x+H_3$ and $s=z+19w/4-v$. Add the following matrix on indices $0,\ldots,3$.

$$
\begin{pmatrix}
0&-c&-t&c+t\\
c&2t-u&s+u-t&-s-c-t\\
u-t&-s-t&2t-u&s\\
t-u-c&s+u+c-t&-s&0
\end{pmatrix}
$$

All three projections are unchanged. The only nonzero axes away from the origin are $t_{10}=P_1,t_{20}=u,t_{03}=v$. On layer two the A endpoint gives a pair event and on layer three the B endpoint gives a triple event. For $n\ge4$ the two trial weights are

$$
s_A(n)=P_2\,1_{\{n=4\}},\qquad
s_B(n)=t_{n-3,3}P_3/(e^c z-v).
$$

Their sums are exactly $P_2$ and $P_3$. The table covers both successful masses and $s_A(n)+s_B(n)\le P_n$. The remainder of each layer is distributed proportionally to the residual count cells. The signed biases therefore cancel for every measurable output event. [UpperAlgebra.lean](UpperAlgebra.lean), [UpperCorner.lean](UpperCorner.lean), [UpperPlan.lean](UpperPlan.lean) and [UpperSplit.lean](UpperSplit.lean) prove the construction. For $c\ge3$ the six-cell correction in [ThreeMoves.lean](ThreeMoves.lean) and the sharper endpoint budget $2P_n+u_n\le Q_n$ give [ThreeSplit.lean](ThreeSplit.lean). The complete upper interval is `upper_diagonal`.

## Lower interval

For $\log 4\le c\le c_*$ take the fixed cutoff $i\ge3$. Use the notation $x,z,w,u,v$ above, and set $d=x^2-2z$. On indices $0,\ldots,4$ add the following matrix.

$$
\begin{pmatrix}
0&-c&c&0&0\\
c&0&-c&d/2&-d/2\\
-c&c&-d&d/2&d/2\\
0&d/2&d/2&-d&0\\
0&-d/2&d/2&0&0
\end{pmatrix}
$$

This leaves $t_{22}=0$. The axes are $t_{10}=P_1,t_{20}=u,t_{02}=v$. The two-point decision determines three disjoint types A, B, R, with probabilities $\alpha=u/p,\beta=v/p,\tau=1-\alpha-\beta$, where $p=P_2$. Type R can have probability zero. Write $N=P_3,q=e^c x,H=q-p$, and set

$$
W=q-N/2,\qquad R=W-v+c,\qquad X=R/\beta,\qquad
Z=(1-4c/(3v))H,\qquad C=W-Z.
$$

For $n\ge4$ put $T_n=t_{2,n-2}=t_{n-2,2}$. Then $\sum_{n\ge4}T_n=R$. Give the A pair trial weight $XT_n/R$ and accept it on type B. Give the B pair trial weight $CT_n/R$ and accept it off type B. Since the rejection terms use the same tested pair across the two ends of each ordering, it suffices to bound the larger of these weights by $P_n$. Both are bounded by $WT_n/R$. The remaining choice weights fill the residual table. The capacity checks at five, six and seven reduce to positive polynomials in $c-693/500$ after substituting the two linear bounds on $e^c$. A factorial-ratio induction covers all larger sizes. See [LowerBudget.lean](LowerBudget.lean), [LowerSegment.lean](LowerSegment.lean) and [PairTrial.lean](PairTrial.lean).

On a triple the desired densities of the chosen pair by type are

$$
A=(H,q-X,q),\qquad B=(N/2,H-Z,N/2).
$$

Write $f=A+B$. Test two candidate pairs with a common point. Given the types $i,j$ the mass for the first candidate is the corresponding entry of

$$
\begin{pmatrix}
N & h & 0\\
2N-h & N & 2N-k\\
2N & k & N
\end{pmatrix},\qquad
h=(f_A-\alpha N)/\beta,\quad
k=(f_R-(1+\alpha-\beta)N)/\beta .
$$

Split that mass between the two sides in the proportions $A_i/f_i,B_i/f_i$. Opposite orientations sum to $2N$ and the weighted row means are $f_i$. Each $f_i$ is strictly positive, as is $\beta$. No division by $\tau$ occurs. On observing the chosen pair the other candidate has a hidden coordinate. On observing the remaining singleton one can first integrate over the coordinate exclusive to the chosen pair and then over the common coordinate. This proves the two conditional laws in [TripleMean.lean](TripleMean.lean) and the deterministic implementation in [TripleContest.lean](TripleContest.lean).

If $d_A,d_B$ are the two endpoint discrepancies, the triple contributes $-p d_A-Xd_B$ to A and $-p d_B+C d_B$ to B. Layer two contributes $p d_A,p d_B$ and the larger layers contribute $X d_B,-C d_B$. The sums cancel exactly. [LowerLayers.lean](LowerLayers.lean) proves the resulting process laws. The lower endpoint $e^c=4$ and the upper endpoint $e^c=1+c+c^2$ are both included.

These two proofs establish the diagonal classification independently of the finite arithmetic certificates. The certificates for the least total and the large-intensity analysis concern different parameter regimes.

## Unequal proportions near one half

For a proportion $\alpha\ge 1/2$ write $f(s)=-\log(s)/(1-s)$. The lower interval has left endpoint $2f(1-\alpha)$ and right endpoint the unique positive solution of
$$
e^{\alpha t}+e^{(1-\alpha)t}=2+t+t^2/2.
$$
The second interval starts at $3f(\alpha)$. These parameters are total input intensities. [NearBoundary.lean](NearBoundary.lean) proves the necessary inequalities, uniqueness of the positive root and the strict separation for all sufficiently close proportions.

The proof separates weak endpoint inequalities from strict inequalities in the construction. [LowerOpen.lean](LowerOpen.lean) gives the latter for the lower table. [NearLow.lean](NearLow.lean) obtains the three weak inequalities directly from the two endpoint conditions then uses the tube lemma on $[2\log 4,6]$. This gives a single neighborhood of one half valid across the first interval, including the moving endpoints.

For the upper table the larger intensity goes to the side tested on layer three, then the two maps are exchanged. [TiltTable.lean](TiltTable.lean), [TiltPlan.lean](TiltPlan.lean) and [TiltLayers.lean](TiltLayers.lean) prove the deformed table, trial weights and position laws. The endpoint at size three gives the required weak inequality. [TiltOpen.lean](TiltOpen.lean) and [NearIff.lean](NearIff.lean) transfer the other inequalities by compactness. For larger totals the construction in [ThreeSplit.lean](ThreeSplit.lean) applies when both rates are at least three and the larger is at most $1001/1000$ times the smaller.

The entry `near_interval` gives the full two-interval equivalence. Combining it with [the minimum construction](MinimumConstruction.md) gives `isolated_but_not_unique` at total $2\log4$.

