# Whole-interval coefficient certificates for moderate Möbius powers

OpenAI Codex. Exact computational certificate with analytic reductions.

Let $F(z)=((1+a z)/(1-bz))^m-1$, where $0\le a,b\le1$ and
$a+b>0$. The previous coefficient theorems handle $m\le2p$ and
sufficiently large $m$ for a valence cap of $p$. The remaining
degrees for $p\in\{2,3,4,5\}$ are certified here. Thus, throughout
this Möbius family at those four valence caps, every Goodman row
is bounded by its $p$th term alone.

## Reduce the parameter region to a closed interval

Write $C_n=[z^n]F$. For $m>2p$, the valence cap is equivalent to
$(a+b)/(1+ab)\le \sin(p\pi/m)$ by the exact polygon formula.
Take a rational upper bound $q<1$ for the sine, obtained by
substituting $x=355p/(113m)$ in the alternating Taylor upper
bound through the $x^9$ term. The replay checks $0<x<1.57$
and rounds the resulting rational value upward. The resulting
enlarged parameter region obeys $0\le b\le q$ and
$a\le (q-b)/(1-qb)$. The coordinatewise ratio monotonicity proved
in `mobius_polygon.md` with levels $n,n+1$ reduces the desired
adjacent comparison to

$$b=qx,\qquad a=\frac{q(1-x)}{1-q^2x},\qquad 0\le x\le1.$$

Here and below the adjacent comparison means
$(n+1-p)C_{n+1}\le(n+p)C_n$. Continuity includes endpoints where
the ratio is undefined. Iterating the comparison from $n=p$
gives $C_n\le D(p,p,n)C_p$ for every $n>p$.

## Exact coefficient intervals and the infinite tail

For $N=\min(m,n)$ set

$$S_n(x)=\sum_{j=0}^N\binom mj\binom{n-j+m-1}{m-1}
                 (1-x)^j[x(1-q^2x)]^{N-j}.$$

Substitution gives $C_n=q^n x^{n-N}(1-q^2x)^{-N}S_n(x)$.
For $n<m$, the gap in the adjacent comparison after extracting
a nonnegative common factor is

$$ (n+p)(1-q^2x)S_n(x)-(n+1-p)qS_{n+1}(x).$$

For $n\ge m$ the gap polynomial is

$$ (n+p)S_n(x)-(n+1-p)qxS_{n+1}(x).$$

`mobius_small_valence.py` forms these polynomials exactly in
$\mathbb Q[x]$. Strict positivity of all Bernstein coefficients
certifies positivity on $[0,1]$. When that test is inconclusive,
positive endpoint values and equal endpoint variations of an
exact Sturm sequence certify positivity on the same interval.
The common factor may vanish at an endpoint, which is compatible
with the required non-strict coefficient inequality there.

For all remaining levels the high-degree recurrence applies on
the original valence region. As in `mobius_large_degree.md`,
$m(a+b)\le2m\tan(p\pi/(2m))\le4p$. With $u=n+1$ and $b\le q$,
the adjacent comparison follows once

$$4p\le (1-q)u+(2p-1)\frac{u}{u-p}.$$

It is sufficient that $(1-q)u\ge2p+1$. The replay checks every
level from $n=p$ up to the integer cutoff and checks the cutoff
inequality exactly. This establishes the result over the whole
continuous parameter region and for all coefficient levels in
the listed valence cases. The proof combines exact rational
certificates with informal analytic reductions and has no new
Lean certification.
