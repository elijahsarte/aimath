# Exact certificates closing the trivalent complex Möbius family

OpenAI Codex. Exact computational certificate with analytic reductions.

For $2\le m<24$, the replay `mobius_trivalent_finite.py` proves
the phase allowance

$$Z_3-|C_3|\le (10/3)|C_1|+(64/21)|C_2|$$

on the entire continuous parameter domain of the complex Möbius
family under trivalence. Together with `mobius_trivalent_large.md`,
this proves every trivalent Goodman coefficient inequality for
the family with $|A|,|B|\le1$ and every integer $m\ge2$. The prior
fourth-row argument is uniform in $m$. The remaining rows follow
from the above allowance because the relative lower Goodman weights
increase with coefficient order and attain $10/3$ and $64/21$ at
order five.

## The domain and the quantity to compare

As before rotate $B=b\ge0$ and let $e=(m-1)(A+B)$,
$w=|e|$, $y=\Re e$, $U=C_2/C_1$, and
$\alpha=(m-2)/(6(m-1))$. The constant case has no coefficient
inequalities to check. Otherwise the desired normalized bound is

$$b^2+bw+\alpha w^2\le \frac{10}{3}+\frac{64}{21}|U|
  +\left|\frac{C_3}{C_1}\right|.$$

Here $U=b+e/2$ and
$C_3/C_1=(b+\lambda_-e)(b+\lambda_+e)$, where
$\lambda_{\pm}=(1\pm\sqrt{1-4\alpha})/2$ lie in $[0,1]$.
The fourth-row analysis gives $0\le w\le\min(10,2(m-1))$.
The parameter condition $|A|\le1$ gives $w\le(m-1)(1+b)$ and

$$y\ge\frac{w^2/(m-1)+(m-1)(b^2-1)}{2b}\qquad(b>0).$$

For $m>6$ take a rational upper bound $q$ on $\sin(3\pi/m)$
from the alternating Taylor expansion used in
`mobius_small_valence.py`. The polygon bound gives $b<1$ and

$$w\le\frac{(m-1)q(1-b^2)}{1-qb},\qquad
y\ge \frac{(q^{-2}-b^2)w^2/(m-1)-(m-1)(1-b^2)^2}{2b(1-b^2)}$$

for $b>0$. In all cases $-w\le y\le w$.

## What each box verifies

Each box is a closed rational interval for $b$ times one for $w$.
The replay starts with $[0,1]\times[0,\min(10,2(m-1))]$ for each
integer $m$ from two through 23. At each box it either certifies
exclusion using one of the displayed necessary conditions,
certifies the comparison everywhere in the admissible part of the
box, or bisects one coordinate. Thus the union of the certified
and excluded boxes covers the original parameter rectangle.

To certify a comparison, bound $b^2+bw+\alpha w^2$ above
using the two upper endpoints. For each feasible phase limit,
bound its quotient below by bounding the numerator below and
choosing the divisor endpoint from the sign of that numerator
bound. A negative numerator bound with zero lower divisor gives
no bound. Together with minus the upper bound on $w$, the valid
bounds yield a rational lower limit $y_0$ for $y$. The squared
norms of $b+\lambda e$ obey

$$|b+\lambda e|^2=b^2+\lambda^2w^2+2b\lambda y.$$

The replay bounds the first two terms below, then uses $y_0$
and a lower or upper bound for $b\lambda$ according to its sign.
The result is truncated below at zero. The slope $1/2$ gives the
lower bound for $|U|^2$ and the product of the other two factor
bounds gives the lower bound for $|C_3/C_1|^2$. Both slopes are
enclosed with exact integer square roots. Taking downward rational
square-root bounds for the two squared norms preserves the final
inequality. No floating-point calculations enter the replay.

The replay verified 1,632 box leaves across all 22 degrees.
This is a whole-domain certificate, with no new Lean verification.
The general Goodman conjecture is still open.
