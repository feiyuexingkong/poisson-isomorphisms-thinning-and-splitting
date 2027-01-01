# Exact feasibility at large input intensity

[LimitTheorem.lean](LimitTheorem.lean) proves the manuscript's large-input criterion in `limit_theorem`, including equality in $V\ge0$, finite support of the test, and both uniform assertions at the limiting threshold. The statement `limit_iff` applies to an arbitrary diffuse probability measure on a standard Borel space. The result above a fixed supercritical rate uses [AwayConstruction.md](AwayConstruction.md). This note explains the separate critical construction used in Lean.

All masses below are probabilities. Write $q_i,p_n,r_j$ respectively for the Poisson laws at $a,a+b,b$. The local sufficient result in `critical_sufficient` assumes $1.289\le b\le1.29$, $B(b)\le10^{-6}$, $V(a,b)\ge0$, and $a\ge\max(10^{60},\exp(4000000))$. These deliberately coarse numerical values simplify the proof of the existence theorem. They give no estimate of the optimal threshold. The finite test upper bound gives $V\le10^{-5}$ in this region.

## Upper rows and reserved columns

The manuscript uses a fixed point to close the remote tail. In Lean, all large columns are reserved before the quantile matching. Choose $R=\lceil40a\rceil$ and $M$ the first index for which $r_{M+1}<\exp(-300a)$. By [ReserveIndex.lean](ReserveIndex.lean) we have $10^7\le M\le a/10000$, and for every $j>M$,
$$
r_j\le r_0 q_{R+j}.
$$
This uses the factorial bound, a one-sided Chernoff bound, and the decreasing ratio $r_j/q_{R+j}$ beyond $M$. In columns $j>M$ use the independent table with the first index replaced by $\max(i,R)$. The total of each such column is exactly $r_j$. Every input mass can afford this reservation. Indeed the excess on diagonal $n$ over the original high-column contribution is at most $r_{n-R}$ for $n>R+M$. It is paid for from $r_0q_n$, leaving at least $r_3 q_{n-3}$ on every such diagonal.

On input totals $n\ge K+2$, demand all $q_i$ at $i>K$ and the mass $Y_K=\Pr(N\ge K+2)-\Pr(I\ge K+1)$ at $i=K$. Subtract the reserved row and input masses and couple the remainders by overlapping their upper-tail intervals. [MatchProof.lean](MatchProof.lean) verifies the shifted tail order. Below $R$ both tails lose precisely the same reservation. Beyond it the term $r_3 q_{i-1}$ alone suffices for the shifted order by two places. In particular the coupling has $j\ge1$ and the mass at $(i,1)$ is exactly $(-\Delta_i)_+$ when $i>K$. The last partially filled row receives only $Y_K$ in column two.

[ExtremeReach.lean](ExtremeReach.lean) proves the remaining matched entries have $j\le M$. For $j\ge3$ a positive entry requires $i+2>1.1a$. For $j\ge10^7$ a geometric comparison of the input and row tails forces $i>1000a$. The shifted convolution bound gives the upper support constraint $j\le M$ on that range. Chernoff bounds in [FarBounds.lean](FarBounds.lean) then give $0\le m_j\le10^{-6}r_j$ for the matched column totals when $3\le j\le M$.

## Local completion below the cutoff

For small rows the proof uses a single weight on input totals. Let
$$
g_n=\left[\min\left\{1-500\frac{a-n}{a},\frac{K-n-5}{10^7}\right\}\right]_0^1,
\qquad H_n=q_n g_n,\qquad Q=\sum_n H_n .
$$
The elementary median and shift estimates give $Q\ge .4999$. Place $V H_{i+1}/Q$ in column one and $(r_j-m_j)H_{i+j}/Q$ in each column $4\le j\le M$. Denote this fixed part by $T$. Write $W_i$ for the mass of $T$ crossing level $i$, and $S_i=F_i-W_i$ with $F_i=\Pr(N>i)-\Pr(I>i)$. The fixed part has row mass at most $.11 q_i$, crossing mass at most $.42q_i$, and $|W_{i+1}/q_{i+1}-W_i/q_i|\le .0005$. See [FreeBounds.lean](FreeBounds.lean).

Use $U_i=Y_i+Z_{i-1}$, where $Y,Z$ are columns two and three. The crossing equations then read $Z_i=S_i-U_i-U_{i-1}$. Set
$$
 U_i=\left(\frac{S_i/q_i-1/5}{1+i/a}+e\right)q_i
 \quad (i+2<K),\qquad U_{K-1}=p_{K+1},\qquad U_{K-2}=F_{K-1}-p_{K+1}.
$$
For $i<K$ compute $Z_i$ by the equation, then $Y_i=U_i-Z_{i-1}$, taking negative subscripts as zero. The total of $Z$ is affine in $e$ with slope $-2\Pr(I<K-2)$. The choice in [Adjust.lean](Adjust.lean) brings its sum to $r_3-m_3$ and satisfies $|e|\le .008$. The proof checks nonnegativity of both columns and the residual axis mass in every row. In particular $Y_i\ge .03q_i$ for $i<K$. Add the mass $q_K-Y_K$ to the last axis cell. The exact input totals follow from the local equations. Total mass and first moment determine columns zero and two by [TableClosure.lean](TableClosure.lean).

## Positions and the final row

[CriticalAxes.lean](CriticalAxes.lean) proves the complete table law. [CriticalPlan.lean](CriticalPlan.lean) charges the two possible partial columns to row four. The long-row trial prices are at most one before $K$. At $K$ the only proper cell is $(K,2)$. The target may equal the input mass there, and cellwise pricing alone would lose this equality case. A transfer of $q_K/10$ in the budget from $(K+1,1)$ to $(K,2)$ suffices. The proof keeps every prescribed success within its own cell. It then invokes the general trial theorem to produce measurable deterministic partitions with both prescribed process laws.
