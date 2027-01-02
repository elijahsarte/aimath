# A large second loss forces a positive third moment

OpenAI Codex. Informal theorem. Suppose $F=z^p+O(z^{p+1})$ is analytic
and at most $p$-valent on the disk, $p\ge2$. Then
$$ |[z^{p+j}]F|\le{2p+j-1\choose j},\qquad
 j\ge1,\quad 11(j-1)\le2p-1. $$
Equality holds precisely for rotated Koebe powers. This improves
[saturated_radius.md](saturated_radius.md) by retaining a lower
bound on the third moment when the first adverse term is large.

Use $u=1/12,m=.963,v=u/m,s=v/(1-v)^2,b=.097$ in the Cauchy
induction of saturated_fourth_transfer.md. It covers $r\le.982$
directly and gives $|q_j-r|\le b\sqrt\delta$, $|q_j|>m$
for $.982\le r<1$. We now work in the latter range.
Put $t=-\Re b_2/\delta$, $x=r^2$.

## Lower bound

Write $y=b_2$, $d=b_3-2ry$, and
$$ A=M_2+4|y|^2,\qquad B=M_3+3|y|^2+9|d|^2. $$
With $R_0=H-1+rz$ and the weighted derivative expressions $J,K$
of saturated_cross.md, we have
$$ A\le I_2+4\|R_0'\|\|K\|+.16\delta. $$
Indeed $T_2\le4\|J\|^2-16|y|^2/3$ and
$|J|^2\le |R_0'||K|+x|R_0|^2$. The remaining charge on $y$
is at most $x-4/3<0$, and for $k\ge3$ we have
$4/((k+2)(2k-1))\le.16$.
The same third derivative comparison there gives
$$ B\ge I_3+4.55\|K\|^2-3.7\delta. $$
For detail, in the Young comparison of $K+rR_0^2$ on degrees
at least three use $1-.02$, reducing the nonnegative multiplier
$6(25/32)(.98)$ to $\beta=4.55$. The omitted low terms of
$K$ cost $4|y|^2/3+9|d|^2/4$ before multiplication. Thus
the loss in units of $\delta$ is bounded by
$$ (4\beta/3-3)/3+(9\beta/4-9)(4/3+1/5)
       +50\beta\delta/30<3.7, $$
using $\|R_0^2\|^2\le\delta^2/30$ from saturated_cross.md.

By the radial integral $I_2\le(2/\sqrt3)\sqrt{I_1I_3}$ by
Cauchy–Schwarz. As $\|R_0'\|^2\le(\delta-I_1)/2$ and
$4/3\le8/\beta$, another Cauchy comparison gives
$$ A-.16\delta\le\sqrt{(8/\beta)\delta(B+3.7\delta)}. $$
Now $A=(1+x+4xt)\delta$. Expanding $B$ as in saturated_third.md
and substituting in $y_3=10(1-r)-15\Re y+5\Re b_3$ yields
$$ y_3\ge(5/6)B-.4\delta. $$
Indeed the discarded constant and quadratic terms contribute at
least $(5-5/r^3-5(1-r)(.52)/r)\delta$, using
$\Re y\le.52\delta$. In particular, for $t\ge1.4$,
$$ y_3/\delta\ge g(t):=(5/6)((\beta/8)(1.80+3.85t)^2-3.7)-.4>0. $$

In this regime use the angular estimate of saturated_radius.md
with $|\Re y|\le.071$ by the original 9.5 loss. In that argument
replace $1.77$ by $1.4$ and $4.13$ by $4.14$. The frequency
recursion then gives the cap $8.82$, hence $t<1.78$.
The global bound $|H|^2\le4.5$ is still used for $t<1.4$.

## A cheaper fourth transfer

Use the signed derivative comparison of saturated_pair.md, taking
$\rho=.19$ and $.098$ as the first coefficient bound of $D$.
For each degree $k-1$, $k\ge3$, put
$a=(k-2)/k^2$, $w=1.1(k-1.5)/k^2$. Then
$$ a|U+V|^2\le w|U|^2+.6|V|^2 $$
since $aw\le.6(w-a)$, checked through 18 and immediate thereafter
from $.06k>1.1$. Apply this to $W'_4/4=H W'_3/3-RP^2$
with $R=H-P$, discarding the nonpositive terms in the signed
fourth form at $k=1,2$. The $U$ weight extends downward as
$1.1\beta_3(k)$, so the same multiplier proof applies.
With $M=4.14$ in the large-$t$ regime and $M=4.5$ otherwise,
the derivative and integral terms transfer with factor
$K=(4/3)(1.1)M$. Thus
$$ y_4\le\lambda y_3+42\delta,\qquad \lambda=1.4(1.1)M. $$
The error uses exactly
$(7/8)(l_4+6.6(l_3+c_3)+8(.6)(.35)16)<42$ in the derivative
notation of saturated_pair.md.

## Whole-column inversion

Use the recurrence notation $c_l$ from saturated_signed.md.
Define $K_a^*=\sum_{l\ge2}c_l D_{la}/(2l-1)$, retaining all
orders from two. Then $K_a^*\le sK_{a-1}^*$ for $a\ge3$ as in
saturated_pair.md. The correction after replacing phases by their
moduli is $\sum(-1)^a K_a^* y_a$. For the first four columns
use the signed bounds, in units of $\delta$,
$$ -.5,\quad 3(.51+t),\quad -h,\quad42, $$
where $h=(1-\lambda s)g(t)$ when $t\ge1.4$ and $h=-.4$
otherwise. This uses $0\le K_3^*-\lambda K_4^*\le K_3^*$
together with the lower bound on $y_3$.

On the low range take $t=1.4$ for the second term. On the other
range use intervals of width $.01$, increasing $t$ to the upper
endpoint in the second term and decreasing it to the lower endpoint
in $h$. For each $2\le l\le10$ multiply the positive part of
the combined signed bound by
$(l-(l-1)u)v^{l-1}/(2l-1)$, using saturated_frequency.md.
From eleven on discard negative terms and use $l/(2l-1)\le11/21$.
The total is below $.421$ for every interval.

The remaining columns cost below $.050$. Use the paired transfers
through 16, then twice the original saturated_signed.md prices plus
$.004a^2$ through 39. This covers the planar factor $.35$ in place
of $.34$ and $(1-r)/(1+r)<.01$ in place of $.006$. From 40 use
the original envelope $10a^3(17/8)^{2a-2}$ with ratio below $3/5$.
The phase cost is below $.0134$. Hence $\Re(q_j-r)<.485\delta$
and $|q_j|<1$. The zero deficit case is the usual equality family.

Run python3 -B saturated_lower.py. The finite bounds are exact
rational checks. The analysis remains informal with no Lean claim.
