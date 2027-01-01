# Counting the components of the feasible set

[OscillationTheorem.lean](OscillationTheorem.lean) proves both equivalents in `FinitePoissonSplitting.oscillation_theorem`. Here $t=b_0$ is the unique positive zero of $B(b)=b/2+be^{-b}-1$. The two constants use the actual derivative of $B$ at $t$.

## From the scalar test to intervals

[Asymptotics.lean](Asymptotics.lean) bounds the error in the expansion of $V$. Multiplication by $\sqrt{2\pi a}$ gives an error at most $6409/a$. In [OscillationScale.lean](OscillationScale.lean) the mean value theorem supplies an $x\in[b,t]$ with
$$
\sqrt{2\pi a}\,B(b)=-(t-b)\sqrt a\,\sqrt{2\pi}\, B'(x).
$$
Write $(t-b)\sqrt a = d f(b)$ with $f$ continuous at $t$ and $f(t)=1$. Fix $0<u<s_-<v<w<s_+<z$. By continuity, choose $\beta\in(0,1)$ close enough to one, a left neighborhood of $t$ and a sufficiently large lower bound on $a$. [PhaseMargins.lean](PhaseMargins.lean) and [PhaseTests.lean](PhaseTests.lean) then give four conclusions, using [the exact large-intensity criterion](LimitTheorem.lean).

* All points with $d\le u$ are feasible.
* All points with $d\ge z$ are infeasible.
* A point of phase zero with $d\le w$ is feasible.
* A point of phase $\beta$ with $v\le d$ is infeasible.

The margin estimates apply for all such $d$ in the neighborhood. They use positivity of $f(b)\sqrt{2\pi}B'(x)$ to compare with each of the four fixed values.

On a period with constant $\lfloor\kappa\rfloor$, [PeriodSlope.lean](PeriodSlope.lean) proves strict decrease of $V$ along both paths. It freezes a minimizing index at the left endpoint and compares the value at the right endpoint to the test with that same index. This avoids tracking changes in the first positive tail difference.

## Counting on the real line

[ComponentCount.lean](ComponentCount.lean) takes the image of the admissible set under the map sending a real point to its connected component in that set. Its cardinality counts the components. Both asymptotics include a separate proof that this image is finite for all sufficiently small positive parameters.

[ComponentWindow.lean](ComponentWindow.lean) proves the following bounds for an interval $[L,H]$ with $L\ge2$. The period coordinate $\kappa$ must be continuous and increasing there, with $x\le\kappa(x)\le x+2$.

* For the upper bound, label the two portions outside the interval separately, and every point of the interval by $\lfloor\kappa\rfloor$. If every label is contained in one component, the count is at most $H-L+6$.
* For the lower bound, take integers $n$ from $\lfloor L\rfloor+3$ to $\lfloor H\rfloor-1$. Continuity gives points with $\kappa=n$ and $\kappa=n+\beta$. If the first points are feasible and the second points infeasible, connectedness separates all the first points. This yields at least $H-L-6$ components.

[PeriodWindow.lean](PeriodWindow.lean) applies these results to the actual scalar test.

## The two scales

For $b=\theta a$, [RayScale.lean](RayScale.lean) uses
$$
d=(t/\theta-a)\sqrt{t\theta},\qquad f(b)=\sqrt b/\sqrt t.
$$
The identity $(t-b)\sqrt a=d f(b)$ is exact. The exterior and interior windows have lengths $(z-u)/\sqrt{t\theta}$ and $(w-v)/\sqrt{t\theta}$. [RayBounds.lean](RayBounds.lean) handles every $a>0$. Any split requires $a\ge\log(1+1/\theta)$, so bounded inputs contribute no components for small enough $\theta$. The uniform results below and above $t$ settle both exterior regions.

For $b=t-\delta$, [FixedScale.lean](FixedScale.lean) takes $d=\delta\sqrt a$ and $f=1$. One initial choice of $u,v,w,z$ furnishes a universal $A_0$. For every fixed $A\ge A_0$ and every fixed $M$, all of $[A,M]$ is feasible for sufficiently small $\delta$. Thus later choices of the four margins can increase the starting point of the estimates without losing control of any part of $[A,\infty)$. [FixedBounds.lean](FixedBounds.lean) uses the lengths $(z^2-u^2)/\delta^2$ and $(w^2-v^2)/\delta^2$.

[AsymptoticCount.lean](AsymptoticCount.lean) multiplies the bounds by the vanishing scale, then sends the four endpoints to their respective limits. It yields both ratios tending to one in the right-hand neighborhood filter.

## The displayed decimals

[ThresholdDigits.lean](ThresholdDigits.lean) proves $1.2897636566<t<1.2897636567$ and
$$
 0.59372 < (s_+-s_-)/\sqrt{t} < 0.593725 .
$$
The root bounds use the exponential series at half the two rational endpoints. For the coefficient, the derivative equals $1/t+t/2-1$. The proof bounds $\pi$ by comparing the sine of the two rational endpoints divided by six with $1/2$, using the complex exponential series with a norm remainder.
