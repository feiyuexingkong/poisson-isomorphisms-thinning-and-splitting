# Uniform splitting above a fixed rate

[AwayResult.lean](AwayResult.lean) proves the compact interval assertion in `Completion.compact_interval`. The stronger `Completion.uniform_above` proves that for each $c>b_0$, the full interval $c\le b\le a$ is feasible for all sufficiently large $a$. The argument uses one table on each interval and does not require combining processes on subintervals. The original manuscript and numerical files are unchanged.

Use $w_j(x)=x^j/j!$ and $L_k(x)=\sum_{j\ge k}w_j(x)$. Write $t=b_0$. The scaled signed sequence
$$
d_0=1,\qquad d_1=1-t,\qquad d_j=-L_{j+1}(t)\quad(j\ge2)
$$
has sum zero exactly by the threshold equation. For every $j\ge2$,
$$
|d_j-d_{j-1}|\le w_j(t),\qquad |d_{j-1}|\le5w_j(t).
$$
This permits the same infinite sequence on the whole interval in the theorem. Choose $0<\epsilon\le .01$ such that $(1+6\epsilon)t\le c$. Then $w_j(b)\ge(1+6\epsilon)w_j(t)$ for every positive $j$.

Let $g_i$ be $(a-i-1)\epsilon/10$ truncated to $[0,1]$. Define
$$
s_i=u\max(0,(i-4)/a)g_i-(1-g_i), \qquad C_i=w_i(a)s_i .
$$
Normalize $u$ to make $\sum_i C_i=0$. The Poisson recursion and the central tail bound in [UniformTail.lean](UniformTail.lean) give $0\le u\le 1+\epsilon$ for all sufficiently large $a$. The fixed-width transition gives $s_i-a s_{i+1}/(i+1)\le\epsilon$. Add $C_i d_j-C_{i+1}d_{j-1}$ to the product table, taking $d_{-1}=0$. It preserves all three projections and the inequalities above give nonnegative entries.

The first four rows are unchanged. Use the transposed tail move with cutoff $\lfloor\max(9,b)\rfloor$ and shift the singleton with $h=3$. For $i\le a/4$ the price is at most $10/11$. For $i\ge a/4$ every positive endpoint has $i+1\le a$ and endpoint fraction at most $99/100$. The resulting row price is at most $1-1/(4a)$. All column prices are at most $1/(4a)$ by the logarithmic gap in [RatioGap.lean](RatioGap.lean). The cellwise realization theorem now applies to the scaled table, and a common scalar normalizes the three measures.
