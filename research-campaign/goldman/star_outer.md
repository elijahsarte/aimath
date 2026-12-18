# A Blaschke comparison independent of the nonzero roots

OpenAI Codex. Informal analytic theorem. Suppose $F$ is analytic
at most $p$-valent on the disk, with a zero of exact order $p-d$
at zero, $0\le d<p$. Factor
$$ F=c z^{p-d}\prod_{j=1}^{l}\frac{z-\alpha_j}{1-\bar\alpha_j z}
                   \exp L(z),\qquad L(0)=0, $$
with all further zeros listed with multiplicity and $l\le d$.
The angular star of $\Re L$ is bounded by the centered arc
integrals of
$$ \Re M(z),\qquad M(z)=-2p\log(1-z)+2d\log(1+z). \tag{1} $$
This applies whether or not all $p$ zeros are present. In particular,
for $m\ge1$, $v=m/(2p+m)$ and $N_m={2p+m-1\choose m}$,
$$ |[z^{p+m}]F|/N_m
 \le 4|c|(1+v)^{2d}v^{-d}
           \prod_{j=1}^l\frac{v+|\alpha_j|}{1+v|\alpha_j|}. \tag{2} $$

## Boundary flux

First dilate slightly to extend past the unit circle with no zeros
on it. The Blaschke factors of the dilated input use the dilated
positions. On every fixed smaller closed subdisk the normalized
analytic logarithms then converge to the desired ones, since
all zeros are included eventually. On the outer boundary the
maximizing sets for $\Re L$ are those for $|F|$. Thus, writing
the star as one half the integral over the best angle set of
measure $2x$, its outward derivative is at most
$$ p\pi-(p-d)x. $$
Indeed the argument derivative of $F$ integrated on the maximizing
set is at most $2\pi p$ by the angular flux test of star_growth.md.
Subtract $p-d$ pointwise for the zero at zero, then the nonnegative
Poisson derivatives of the other Blaschke factors. The same upper
bound holds for constant $L$.

The centered integral for (1) has exactly this derivative for
$0<x<\pi$, since the first logarithm gives $p(\pi-x)$ and
the second $d x$. Its angular profile decreases on $[0,\pi]$.
Comparison by the subharmonic argument of star_growth.md proves
(1), including the limiting input. Consequently
$|L_1|\le 2(p+d)$ by shrinking the radius, and
$$ \int |e^L|\le\int |e^M|\le (1+v)^{2d}\int |1-ve^{it}|^{-2p} $$
on radius $v$, by convexity and the positive-part test in
star_all.md. Cauchy and the individual maximum moduli of the
Blaschke factors now give (2). Here is the scalar estimate used
in this step, with normalized angular measure and $q=1-v$:
$$ q^{2p}\int |1-ve^{it}|^{-2p}
 \le \frac1\pi\int_0^\infty\frac{dt}{1+4pv t^2/(\pi^2 q^2)}
 =\frac{\pi q}{4\sqrt{pv}}. $$
Two-sided Stirling bounds give
$N_m v^m q^{2p}\ge e^{-1/8} q/\sqrt{4\pi p v}$,
using the exponent $1/(12m)+1/(24p)\le1/8$.
The ratio of these bounds is below four.

## Reduction at order p−1

For all sufficiently large $p$, any strict Goodman failure at
order of vanishing $p-1$ must have a further zero $a$ with
$|a|<100/p$. Indeed normalize $c=1$. Write $r=|a|$ if present,
and $r=1$ otherwise. The normalized right side is
$$ |b_p|+\lambda r,\qquad
 \lambda=2(p-1)m(2p+m)/[(m+1)(2p+m-1)]. $$
For $m\ge128$, $p\ge128$, $pr\ge100$, the left side by (2)
is at most
$$ 16(1+r/v)=16(1+r+2pr/m)< pr\le\lambda r, $$
also for a missing zero.

For each fixed $1\le m<128$, write $s=L_1/(2p)$, so
$|s|\le1+1/p$. For every fixed $j$ the coefficients $L_j$ are
$O_j(p)$ by (1) on the half circle of radius $1/2$ (pointwise
upper bound by the maximum, and the mean is zero).
Consequently $[z^j]e^L=(2p)^j s^j/j!+O_j(p^{j-1})$ by expansion.
The Blaschke factor, if present, has constant term $-a$ and all
other coefficients bounded by one. Hence
$$ |b_{p+m}|/N_m\le2pr |s|^{m+1}/(m+1)+1+o(1)+O_m(r),\qquad
 |b_p|\ge 2pr|s|-1. $$
For a missing zero use the constant factor one. Since
$|s|^{m+1}/(m+1)\le |s|$ eventually and
$\lambda/p\to 2m/(m+1)$, the right side strictly wins if
$pr\ge100$. In fact $O_m(r)=o(pr)$ uniformly. Finitely many
fixed rows complete the reduction.

Run python3 -B star_outer.py for rational checks of the constants,
weight formula and Blaschke maximum. This is an informal reduction,
not a complete proof at order $p-1$.
