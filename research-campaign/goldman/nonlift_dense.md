# Explicit examples outside the closure of polynomial lifts

OpenAI Codex. Informal theorem. For every $p\ge2$ there is a
polynomial of exact valence $p$ on the unit disk that satisfies
every Goodman row and lies outside the locally uniform closure
of the degree-at-most-$p$ polynomial lifts of univalent functions.
Its derivative has more than $p-1$ distinct zeros in the disk.
An explicit small parameter maintains the valence upper bound.

## A bivalent polynomial with many critical points

Let $N\ge3$, choose $0<\delta\le1/(8N)$, set
$\varepsilon=\delta^2/(2N)$ and $a=(1+\varepsilon)/N$, and let
$F(z)=z-a z^N$. If $z\ne u$ in the disk and $F(z)=F(u)$, their
divided difference gives

$$
\sum_{i=0}^{N-1} z^{N-1-i}u^i=1/a.
$$

Each summand $t_i$ has modulus at most one, so
$\sum_i(1-\Re t_i)=N\varepsilon/(1+\varepsilon)$.
It follows that $|t_i-1|<\delta$ for every $i$. In particular
$|z^{N-1}|\ge1-\delta$, $|z^{N-2}(z-u)|<2\delta$, and hence
$|u/z-1|<2\delta/(1-\delta)\le1/(3N)$.

If there were three distinct preimages $z,u,v$, the second divided
difference would vanish. That difference is $-a$ times
$\sum_{i+j+k=N-2}z^iu^jv^k$. After division by $z^{N-2}$, each
summand differs from one by at most
$(1+1/(3N))^{N-2}-1<1/2$, so the sum has strictly positive real
part. The bound follows by expanding $(1+1/(3N))^N$ and comparing
to the geometric series of ratio $1/3$. This proves bivalence
since all $N-1$ critical points are simple and interior.
There is an open set of values with two distinct preimages by the
local degree two at any of these critical points.

For later use, every double value lies within $10\delta$ of
$\kappa\xi$, where $\kappa=1-1/N$ and $\xi$ is some $(N-1)$st
root of unity. In fact $|z^{N-1}-1|<\delta$ for a double value.
It gives $1-|z|<\delta$ and the unit phase of $z^{N-1}$ is within
$2\delta$ of one. The nearest root of unity then differs in
angle from $z$ by at most $\pi\delta/(N-1)<2\delta$, by the chord
bound on the unit circle. Thus $|z-\xi|<3\delta$, and

$$
|F(z)-\kappa\xi|\le (1+aN)|z-\xi|+\varepsilon/N <10\delta.
$$

## Even valence

For $p=2m$ use $N=3m+1$, $\delta=1/(8N)$, and $f=F^m$.
Its valence is at most $2m$. Choose a nonzero double value $w$
of $F$. Because $m$ divides $N-1$, every $m$th root of $w^m$ is
a double value by rotational symmetry. Thus $f$ has exact
valence $2m$. The $N-1=3m$ critical points of $F$ persist for $f$.

The coefficient $b_m$ is one. All other nonzero coefficients have
moduli $\binom m r a^r\le1$ since $ma<1$. Also $D(p,m,n)$
increases at $n\ge p+1$ by its interpolation formula

$$
D(p,j,n)=\frac{n}{j}\prod_{\substack{1\le i\le p\\i\ne j}}
\frac{n^2-i^2}{|j^2-i^2|}.
$$

At $n=p+1$ the weight is
$j\binom{2p+2}{p+1-j}/(p+1)\ge 2j$, by binomial unimodality.
Thus $b_m$ alone pays every Goodman bound.

## Odd valence

For $p=2m+1$ choose a prime $q\ge2m+3$, take $N=q+1$, and set

$$
\delta=\frac{1}{128N(m+1)(2m+1)^{q-2}}.
$$

Let $x_c=(1+\varepsilon)^{-1/(N-1)}$. The midpoint $w_*$ of
$F(1)$ and $F(x_c)$ has two distinct real preimages in $(0,1)$,
since $F$ increases before $x_c$ and decreases after it. In addition
to $1-a<w_*<1$, we have $|w_*-\kappa|\le\varepsilon/N<\delta$
since $F(1)=\kappa-\varepsilon/N$ and $F(x_c)=\kappa x_c$.
Put $f=P(F)$, where $P(w)=w(w-w_*)^m$.

A sufficiently small nonzero target has one preimage under $P$ near
zero and $m$ near $w_*$, all distinct. The near-zero point has at
least one preimage under $F$. The other $m$ have two each because
$w_*$ is a double value with two noncritical preimages. Thus the
valence of $f$ is at least $2m+1$. To exceed this count, every one
of the $m+1$ roots of $P(w)$ at some value would have to be a
double value of $F$. Their sum is $mw_*$, so the preceding
proximity estimate would give

$$
\kappa\left|\sum_{i=1}^{m+1}\xi_i-m\right| < 11(m+1)\delta
$$

for $q$th roots of unity $\xi_i$. The expression inside the
modulus is nonzero. Indeed, for a primitive $q$th root it is
the evaluation of an integer polynomial of degree at most $q-1$
whose value at one is $1$. If it vanished, that polynomial would
be an integer multiple of the $q$th cyclotomic polynomial, whose
value at one is $q$. The field norm of the nonzero evaluation
has absolute value at least one, and every conjugate has modulus
at most $2m+1$. The displayed modulus is therefore at least
$(2m+1)^{-(q-2)}$, a contradiction. This proves exact odd valence.
The $q>2m$ critical points of $F$ persist for $f$.

Here $|b_1|=w_*^m$. The sum of absolute coefficients of $f$
is at most $(1+a)(1+a+w_*)^m$, by expanding the composition
and applying the triangle inequality. As $a<1/3$ and
$w_*>1-a>2/3$, division by $w_*^m$ gives at most $(4/3)3^m$.
The weight $D(p,1,p+1)$ is the Catalan number $C_{2m+2}$, which
exceeds $(4/3)3^m$. It holds at $m=1$ and persists by
$C_{r+1}/C_r=2(2r+1)/(r+2)\ge2$ for $r\ge1$. Monotonicity
of $D(p,1,n)$ gives every row.

## The approximation obstruction

If $\phi$ is univalent, $\phi'$ never vanishes, and the zeros
of $(P\circ\phi)'$ correspond to zeros of $P'$ in the image.
Every nonconstant lift with $\deg P\le p$ has at most $p-1$
distinct critical points in the disk. A locally uniform limit
has locally uniformly converging derivatives by Cauchy's formula.
Each of the constructed examples is nonconstant and has more
than $p-1$ distinct critical points, so disjoint small disks
around them and Rouché's theorem rule out such a limit. This
gives a finite-valence obstruction to extending a lift theorem
by approximation alone.

Run python3 -B nonlift_dense.py. It checks 333 rational
parameter profiles and 210 divided-difference identities.
The analytic proof has no Lean certification.
