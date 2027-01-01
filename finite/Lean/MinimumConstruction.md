# A direct construction at the minimum total intensity

[MinimumComplete.lean](MinimumComplete.lean) proves the exact half-line of possible totals and the equality cases for every diffuse standard Borel probability space. The proof replaces the 37-column LOW system with explicit weights on the first five layers. The manuscript and its numerical certificates remain unchanged. The middle interval is covered by a second explicit construction below, replacing both 26-column MID systems.

Let $(a_0,b_0)$ be the ordered critical pair. The construction works along $(a,b)=(ta_0,tb_0)$ for $1\le t\le 43/40$ and locally around $(a_0,b_0)$ whenever the pair and parity inequalities hold. Use $t=1$ for the local construction. The ray overlaps the equal-rate interval at total $2\log 4$.

## Counts

Write $l=a+b$, $P_n=l^n/n!$, $Q_n=e^b a^n/n!$, $R_n=e^a b^n/n!$, $p=P_2$, $u=e^a+e^b-2-l$, $w=p-u$, $x=1-(e^b-1)/l$, $y=1-x$, $\rho=w/(2xyp)$. Write $D=Q_2-p$ and $F=\cosh(a)\cosh(b)+1+l-e^a-e^b$, $d=\max(0,F-D)$, $e=\max(0,D-F)$.

Use the three-arm tail at $n\ge6$ of [minimum.tex](../minimum.tex). Its middle sizes are $i(n)=\lceil n/2\rceil+1_{4\mid n}$ and $j(n)=n-i(n)$ and its middle mass is $z_n$. For each $n\ge6$, subtract from $P_n$ the amounts still needed in row and column $n-1$ after counting all middle masses. The resulting coordinate update is monotone on the product of the intervals $[0,P_n]$. [ArmSystem.lean](ArmSystem.lean) takes its least fixed point by the Knaster–Tarski theorem. The four numbers used below are $r_3=R_3-z_6-z_7-z_8$, $q_3=P_4-F-r_3$, $q_4=Q_4-z_7$, $r_4=R_4-z_9$.

The low cells of the count table are
$$
t_{00}=1,\quad t_{10}=xl,\quad t_{01}=yl,\quad
t_{20}=u,\quad t_{11}=w,\quad t_{02}=0,
$$
$$
t_{21}=w-d+e,\quad t_{12}=P_3-t_{21},\quad
t_{22}=F,\quad t_{13}=r_3,\quad t_{31}=P_4-F-r_3,\quad
t_{41}=q_4,\quad t_{14}=r_4,\quad t_{32}=P_5-q_4-r_4.
$$
All axes above two and all other low cells vanish. This yields the required row and column sums at indices 0 and at least 4, as well as row 2 and column 3. The four missing equations (rows 1 and 3, columns 1 and 2) follow by total mass on each side, total point count, and parity. In fact the only even-even cells are $(0,0),(2,0),(2,2)$.

## Positions

Use a measurable red region of measure $x$. Write $r_i$ for its indicator at coordinate $i$, $\delta_i=r_i-x$. The singleton rule gives red to A and blue to B. For a pair use a symmetric event $E$ contained in mixed pairs with conditional density $\rho$ on mixed pairs against either one-point test. After division by $p$, purify weight $2\rho(1-r_0)r_1$ for the ordered singleton split and $1-\rho 1_{\rm mixed}$ for all to A. The support guarantee in [LowSupport.lean](LowSupport.lean) forces the first coordinate blue and the second red for the split choice. [LowPairBatch.lean](LowPairBatch.lean) proves the one-coordinate tests. On $E$ the split sends blue to A and red to B. On the complement A receives both almost surely.

Let $m=w/p=2xy\rho$, $P=P_3-e$, $s=p-d/m$, $W=w-d=sm$, $K=3P-2s\rho$. In the following batches, weights are per ordering and are averaged over all permutations. On a triple let the A-pair weight be $e+s1_E(0,1)$. Under the A-singleton choice, when all three colors agree, give weight $P$. Otherwise put weight zero if the first two colors agree, and
$$
 h(r_0,r_2)\, (3P-2s1_E(0,1))
$$
if they differ. Here $h(1,0)=(Px-W)/(xK)$, $h(0,1)=(Py-W)/(yK)$, and $h(1,k)+h(0,k)=1$. Opposite orientations of each mixed pair sum to a constant once success is included. The two mixed pairs of any nonmonochromatic triple therefore give total weight $6P$ in addition to the constant part $6e$. The B singleton is uniform. The B pair law is uniform. Conditional on a blue pair the weight is $yP+xK h(1,0)=P-W$, and analogously on a red pair. The sum of the two weights for a mixed pair in its two orientations is $2(P-W)$. The A singleton bias is $-W(1/x-1/y)$ times the centered one-point indicator.

For $n=4,5$ let $c_5=29t^3/100$ and $c_4=l-w/x-c_5$. Replace weights $t_{1,n-1},t_{n-1,1}$ by
$$
 t_{1,n-1}-c_n\delta_0,\qquad t_{n-1,1}+c_n\delta_{n-1}.
$$
The larger outputs are unchanged. On layer four add to the A pair weight $F$ the correction $L(0,1)=d(1_E(0,1)/m-1)$. Set $g(i)=d(1/x-1/y)\delta_i/2$. The conditional mean of $L$ in either coordinate is $g$ evaluated at the other. Add $-L(0,1)+g(1)-g(0)$ to the A singleton weight. This preserves the permutation total and the B triple law, and contributes $-2g$ to the A singleton. Along the lower ray $d=0$, and near the minimum $d$ is small by continuity. The A pair discrepancy cancels because $s+d/m=p$. The A and B singleton discrepancies cancel separately.

## Verification of bounds and cancellation

[LowTail.lean](LowTail.lean) proves that the update stays in the required product of intervals. [LowBounds.lean](LowBounds.lean) applies the recursion to bound the first middle masses. It proves $r_3\ge 495t^3/1000$, $r_4\ge 23t^3/100$, $q_3\ge 1/4$, $q_4\ge 1/5$ and $t_{32}\ge0$. [LowRay.lean](LowRay.lean) proves the two necessary inequalities throughout the short ray. [LowPlan.lean](LowPlan.lean) combines these estimates with the closure of the four missing margins. The exponential bounds come from rational Taylor estimates in [ExpCorners.lean](ExpCorners.lean).

[LowTransfer.lean](LowTransfer.lean) and [LowProjection.lean](LowProjection.lean) justify replacing the pair event by its conditional density under tests that omit one of its coordinates. For the B pair, the projection averages both orders of the visible pair. The same deterministic pair event is used at sizes two, three and four. These steps preserve the full position laws.

Write $X$ for the discrepancy of the red region from a uniform singleton of mass $x$ on any measurable output test. Write $Y$ for that of the pair event from a uniform pair of mass $m$. The errors in the two margins on successive input layers are

| Size | A | B |
| --- | --- | --- |
| 1 | $lX$ | $-lX$ |
| 2 | $-(w/y)X-pY$ | $(w/x)X$ |
| 3 | $-W(1/x-1/y)X+sY$ | $0$ |
| 4 | $-(c_4+d(1/x-1/y))X+(d/m)Y$ | $c_4X$ |
| 5 | $-c_5X$ | $c_5X$ |

Both columns sum to zero. All other layers have zero error. [LowAdmits.lean](LowAdmits.lean) assembles the five deterministic rules and the tail into a measurable partition. It proves attainment, the local equivalence with $D,F\ge0$, and the entire short ray.

## Consequences

The ordered critical pair satisfies $2.57980624<a_0+b_0<2.57980625$. Equality of the total forces the pair up to exchange. The lower ray and the equal-rate construction cover $[a_0+b_0,2c_*]$ and $[2\log 8,\infty)$. In particular the equal split at total $2\log 4$ is locally isolated in proportion but an unequal split at that same total also exists. The rational endpoint estimates $3.586\le 2c_*$ and $2\log8\le4.159$ are included in [MinimumTheorem.lean](MinimumTheorem.lean). It therefore suffices to cover $[3.586,4.159]$.

## Middle interval

Set $a=87t/125$ and $b=38t/125$ on $3586/1000\le t\le4159/1000$. In this subsection use
$$
v=e^b-1,\qquad u=t-v,\qquad d=e^a-1-u-P_2,\qquad S=P_3-d,
\qquad g=3t/2-1343/250.
$$
Here $P_n=t^n/n!$. Send a singleton to A on a measurable red region of measure $u/t$ and to B elsewhere. Send every pair intact to A. This removes both pair events from the proof. The only other whole-input mass is $d$ at $(3,0)$.

For the count table first apply the fixed-cutoff tail adjustment in [the diagonal construction](AnalyticConstruction.md) with $H_i=0$ below three, separately at rates $a$ and $b$. Complete the finite square $0\le i,j\le5$ by prescribing the axes above and
$$
t_{21}=u,\qquad t_{23}=g,\qquad
t_{25}=t_{33}=t_{34}=t_{35}=t_{43}=t_{53}=t_{54}=0.
$$
[MidMove.lean](MidMove.lean) gives the linear correction preserving all three projections for arbitrary input changes, and [MidTable.lean](MidTable.lean) substitutes these prescriptions. In particular $t_{12}=S-u$.

For a triple let $\delta_i$ be the red indicator of coordinate $i$ minus $u/t$. Give weights $d$ to all three for A, $t_{12}-t\delta_0$ to the first point for A, and $t_{21}+t\delta_2$ to the first pair for A. All weights are nonnegative because $t_{12}\ge v$ and $t_{21}=u$. The signed terms cancel after averaging over permutations. For either two-point output the omitted coordinate integrates out, while the two singleton outputs receive exactly the opposite discrepancies to those from size one.

Purifying this rule produces a whole-triple event of relative mass $d/P_3$ against every test omitting a coordinate. At sizes four and five test a candidate triple and give the triple to A on the complement of that event. The test weights are $18P_3/25$ and $7P_3/25$, respectively. They sum to $P_3$, so their two corrections cancel the remaining triple discrepancy. On failure place two tested coordinates at opposite ends of the ordering so that each proper output omits at least one. Fill the residual table in proportion to the remaining masses, as in the upper diagonal construction.

The nontrivial reserve checks are
$$
t_{31}\ge18S/25,\quad t_{32}\ge7S/25,\quad
P_4\ge18P_3/25,\quad P_5\ge7P_3/25.
$$
[MidBounds.lean](MidBounds.lean) bounds each exponential by expanding from the left endpoint to degree three with an explicit fourth-order upper error. [MidSigns.lean](MidSigns.lean) uses the substitution $t=(3586+4159z)/(1000(1+z))$ for $z\ge0$ and checks the right endpoint separately. Clearing denominators gives polynomials with nonnegative coefficients. [MidPlan.lean](MidPlan.lean) combines the bounds. The layers in [MidOne.lean](MidOne.lean), [MidThree.lean](MidThree.lean) and [MidHigh.lean](MidHigh.lean) give [MidAdmits.lean](MidAdmits.lean). This verifies the whole middle interval on every diffuse standard Borel probability space.
