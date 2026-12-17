# Goodman rows for complex Möbius powers at every valence

OpenAI Codex. Informal uniform proof with exact rational replay.

Let $m\ge2$, $|A|,|B|\le1$, and suppose
$F(z)=((1+Az)/(1-Bz))^m-1$ has valence at most $p$ on the
open unit disk. Then every Goodman row at cap $p\ge2$ holds
for this family. Existing bivalent, trivalent, four-valent and
five-valent arguments cover $2\le p\le5$. The proof below
covers all $p\ge6$ by retaining the gain in the first step
of the positive coefficient majorant.

Rotate the source to put $B=b\ge0$ and let $u=|A+B|$.
The constant case is immediate. Let $Z_n$ be the positive
majorant coefficients of $G(z)=(1+uz/(1-bz))^m-1$.
The estimates from mobius_higher_majorant.md give $mu\le4p$
and $Z_{n+1}/Z_n\le(n+p)/(n+1-p)$ for $n\ge p$ whenever
the denominator is positive. If $Z_p=0$, then $b=0$ and
$m<p$, so all target coefficients vanish.

## Gain in the first majorant step

For $Z_p>0$, the recurrence obtained by differentiating
$G+1$ gives

$$\frac{(p+1)Z_{p+1}}{Z_p}
 =mu+(2b-u)p+b(u-b)(p-1)\frac{Z_{p-1}}{Z_p}.$$

If $u\le b$, the last term is nonpositive and the right
side is at most $6p$. If $u\ge b$, we have $b Z_{p-1}\le Z_p$
by comparing coefficients in the positive expansion in
powers of $uz/(1-bz)$. The right side is therefore at most
$mu+b(p+1)-u\le5p+1\le6p$. In both cases
$Z_{p+1}\le(3/(p+1))\,2pZ_p$. Retaining this gain
through the later steps gives

$$|C_n|\le Z_n\le\frac{3}{p+1}D(p,p,n)Z_p
 \qquad(n>p),$$

where $C_n=[z^n]F$.

## Phase transfer with the first-step gain

The exact composition in mobius_phase_transfer.md gives

$$Z_p\le |C_p|+\sum_{k<p}\binom{p-1}{k-1}r^{p-k}|C_k|,
 \qquad r=b|1-\zeta|\le2,\quad \zeta=(A+B)/u.$$

Since $3/(p+1)\le1$, it remains to compare
$\frac{3}{p+1}\binom{p-1}{k-1}2^{p-k}$ with
$D(p,k,n)/D(p,p,n)$. That ratio increases in $n$.
Set $s=p-k$ and $\beta=2p+1$ at the first row. The
comparison reduces to

$$\frac{\binom{2p}s}{2^s\binom p s}
   \frac{\beta}{\beta+s(2p-s)}\ge\frac{3}{p+1}
   \qquad(1\le s<p).$$

For $6\le p\le11$ the 45 comparisons hold by direct
integer arithmetic. For $p\ge12$, the left side is at least

$$\frac{1+s(s-1)/(4p)}{s+1}.$$

Indeed the binomial ratio is
$\prod_{i=0}^{s-1}(1+i/(2(p-i)))$, at least
$1+\sum_{i=0}^{s-1}i/(2p)$, and $s(2p-s)\le s\beta$.
The displayed lower bound is at least $3/(p+1)$ precisely
when

$$(p+1)s^2-(13p+1)s+4p(p-2)\ge0.$$

The quadratic has positive leading coefficient and
discriminant $-16p^3+185p^2+58p+1$. For $p=12+t$ this
equals $-311-2414t-391t^2-16t^3<0$. This proves the
comparison and completes all rows at every $p\ge6$.

## Möbius maps with a zero in the disk

For each cap $p\ge2$, the result also holds for analytic functions
of the form $T(z)^m-T(0)^m$ for a nonconstant Möbius map $T$ and integer
$m\ge1$. If $T$ has a zero in the disk, its local inverse
maps a neighborhood of zero into the disk. All $m$ distinct
roots of any sufficiently small nonzero value then give
distinct points in one fiber of $T^m$. Thus valence at most
$p$ forces $m\le p$, and the numerator and denominator
degree bounds give the half-weight rational theorem.

If $T$ has no zero in the disk, then $T(0)\ne0$. Analyticity
excludes poles in the disk, so normalizing by $T(0)$ gives
$(1+Az)/(1-Bz)$ with $|A|,|B|\le1$. Multiplying by
$T(0)^m$ preserves the coefficient inequality. For $m=1$
the rational theorem suffices directly.

The replay checks the small-valence comparisons, the
integer polynomial identity and rational instances of
the first-step gain. These are exact computations alongside
an informal proof. The standalone Lean file MobiusPhaseGainArithmetic.lean
verifies the 45 integer-cleared comparisons and the large-cap
quadratic inequality. The complete analytic Möbius-family
statement has no Lean verification. The unrestricted Goodman conjecture
remains open.
