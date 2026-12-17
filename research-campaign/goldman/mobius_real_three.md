# Trivalent real powers of complex Möbius maps

OpenAI Codex. Informal proof with exact finite scalar and interval checks.

Assume $p=3$ under the hypotheses of
[the middle-valence argument](mobius_real_middle.md), retaining its notation.
Then all Goodman rows hold for every real exponent in this family under
the trivalence bound. Here $w_1=w_2=7/3$, $w_3=1$, and $D_n=\binom{n+2}5$.
Negative powers follow as before by reciprocation. We can assume $u,m>0$.

## First rows and small integer parts

Write $a_j=|C_j|/S$. From $a_2\le3/7$, $a_3\le1$ and

$$(j+1)a_{j+1}\le(12+2j)a_j+(j-1)a_{j-1}$$

we get $a_n<D_n$ for $n=4,5$. This uses $mu\le12$ and
$|m(A+b)+j(b-A)|\le12+2j$. For $d=0$, the derivative bound suffices.
For $d=1,2$ repeat the small-part estimate from the middle range,
now from $N=6$. Indeed
$3/7+2E(2,\max_{d=1,2}\binom6d/\binom2{d-1})<56=D_6$.
For the rest of the proof $d\ge3$.

## Signed numerator, $u<v$

We again prove the consecutive ratio bound for the series
$H=(U^d-1)(1-vz)^{-h}$, with scaled ratio
$(j+1)H_{j+1}/H_j\le L=(j+1)(j+3)/(j-2)$ for $j\ge3$.
The initial estimate $12+1+6+1/3\le24$ holds. At $j\ge4$ retain
the notation $e=v-u$, $\delta=1-v$. The recurrence comparison in
the middle range gives slack at least

$$j\delta(\delta+u)+\frac{15}{j-2}+\frac{5ve(3-h)}{j+2}
 -\frac{duQ_j}{H_j}+6\delta(1+v)-(m-6v)u-\delta e.$$

When $m\le6$ the last three terms are nonnegative and
$duQ_j/H_j\le v/j$, so we are done. Otherwise $d\ge6$ and
$\delta>0$. Retain the first two terms of the integer binomial
expansion of $U^d-1$ in $uz/(1-vz)$. This improves the estimate to

$$\frac{du Q_j}{H_j}\le
\frac{hv}{j}\left(1+\frac{(d-1)(j-1)u}{2(1+h)v}\right)^{-1}
\le\frac{cv}j,$$

where $c=8/23$ if $e\le v/2$ and $c=1$ otherwise. The formula also
holds for $h=0$, since $Q_j=0$. As $j/(j+2)\ge2/3$, the first four
terms in the slack are at least $2\sqrt{M\delta(\delta+u)}$ with

$$M=15-cv+20ve/3.$$

Use the same convexity argument in $y=u/\delta$ as in the middle proof.
At the upper endpoint $V=q(1+v)/(1-qv)$, do not replace $v$ by one.
The sine estimate instead gives

$$\frac{(m-6/q)V}{\sqrt{1+V}}
\le \frac{12}{\pi}(1+v)\sqrt{\frac{1-q}{1-qv}}
\le \frac{12}{\pi}(1+v).$$

The inequality $4M>((600/157)(1+v)+e)^2$ completes this step.
It suffices by concavity in $e$ to check $e=0,v/2,v$, using the
larger cost at $v/2$. At each endpoint the difference is a quadratic
in $v$ with negative derivative on $[0,1]$ and positive minimum at one.
The exact script verifies these tests.

### Bounding coefficients through degree six

Here $v=b$, $R=b|1-\zeta|$. Write
$g=|1-v^2+vu\zeta|$. Then

$$g^2=(1-v^2+vu)^2-(1-v^2)uR^2/v,\qquad
|A|^2=(v-u)^2+uR^2/v.$$

We have $u\le g\le1$. The lower bound follows by subtracting $u^2$
and using $(1-v^2)(1-|A|^2)\ge0$. The polygon argument for $m>6$
gives $mu/3\le \pi u/\arcsin(u/g)$, which is also true for $m\le6$.
For $u>0$ this is bounded by

$$\frac{22g/7}{\sum_{k=0}^4\binom{2k}k (u/g)^{2k}/(4^k(2k+1))}.$$

Use boxes in $(u,v,R)\in[0,1]^2\times[0,2]$, discarding boxes forced
to have $u>v$, $R>2v$, $|A|^2>1$ or $g^2<u^2$. To upper bound $g^2$
use one and the displayed formula with upper bounds in the positive
product $vu$, lower $v$ in the initial $1-v^2$, and a lower bound
for the subtracted nonnegative term. Round the square root upward on
the $10^{-4}$ grid, including at zero. Substituting this upper bound
and the lower bound on $u$ gives an upper bound $B$ on $mu/3$.

For $j=3,4,5$, the signed recurrence for $U^d$ gives
$z_{j+1}\le (3B+(2v-u)j)z_j/(j+1)$. Let $c_3=1$ and iterate these
multipliers with upper $v$ and lower $u$ to obtain $c_4,c_5,c_6$.
With $r$ the upper endpoint of $R$, the test is

$$3/7+2E(r,c_3+c_4+c_5+c_6)<56.$$

This covers the absolute fractional numerator, since all $H_j$ for
$j\le6$ are at most $\sum_{i=1}^6 z_i$. The bound then propagates
to every $n\ge6$ by the proved ratio inequality.

## Nonnegative numerator, $u\ge v$

For $3\le j\le6$, the linear coefficient in the complex recurrence
is at most $12+j$ in modulus. Indeed when $m\ge j$, use
$|(m-j)u\zeta+2jb|\le mu+j(2b-u)\le12+j$ since $u\ge b$.
When $m<j$, use $|(m-j)A+(m+j)b|\le2j$. Thus replacing $12+2j$
by $12+j$ in the first recurrence proves the rows up to $n=7$.

Apply the Jensen bound to $G=U^d(1-vz)^{-h}$, as in the middle range.
At $j=3,\ldots,7$ take $X=6+\sqrt{36+j^2}$.
For $j\ge8$ put $t=j-2$, $L=j+6+15/t$. When $t\le10$ the choice
$X=L$ suffices. For larger $t$ take

$$X=L+3(1-10/t)/t.$$

Indeed $L^2-12L-j^2=-6+60/t+225/t^2$ and $L-6\ge t$. Thus the
extra ratio factors $X/L$ are at most $1+3(1-10/t)/((t+2)(t+8))$,
since $L\ge t+8$. The total product is at most $1/(1-F)$, where

$$F=\sum_{t=11}^{500}\frac{3(1-10/t)}{(t+2)(t+8)}+3/500<1$$

by integral comparison of the remaining $3/t^2$ tail. All $H_j$
through three are bounded by $E(1,1)S$ and $G_3\le(10/9)H_3$.
Thus all rows from eight onward follow from the verified inequality

$$\frac37+\frac{2(10/9) E(1,1)}{1-F}
\prod_{j=3}^7\frac{6+\sqrt{36+j^2}}{j+1}<252=D_8.$$

## Verification scope

Run `nice -n 15 python3 -B -X utf8 mobius_real_three.py`.
It verified the finite constants, 537 signed coefficient boxes
(maximum depth 14) and 1,056 rational coefficient controls.
All square roots are rounded upward by integer arithmetic.
The analytic deductions are informal and the controls are examples.
This is a restricted family result, without new Lean certification.
