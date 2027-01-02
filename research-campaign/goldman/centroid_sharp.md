# Exact endpoint criterion for the centroid relaxation

OpenAI Codex. Informal proof with rational controls.

Fix
$$ Q(z)=\prod_i(1+b_i z)\prod_j(1-d_j z)^{-1},\qquad
0\le b_i,d_j<1,$$
with finite products. Write $X=Q(1)$, $\alpha=Q'(1)/X$, $Z=X/Q(-1)$.
For all integers $p\ge1$ consider normalized primitives
$$F'(z)=\frac{P(z)Q(z)}{(1-z)^{2p+1}},\qquad \deg P\le p.$$
Impose the **centroid condition**
$$ P(1)=0\quad\text{or}\quad
\Re\frac{pP(1)-P'(1)}{P(1)}\ge\frac12+\alpha.$$
By [centroid_product.md](centroid_product.md), $p$-valence implies this.

**Theorem.** All Goodman rows hold for every primitive in this
centroid class at every $p$ if and only if
$$ X\le1+2\alpha,\qquad Z\le 2(1+2\alpha).$$
In particular the conditions give the Goodman inequalities within
this family, in the sense that every $p$-valent primitive of the
displayed form satisfies all rows when the conditions hold.
Necessity is only for the relaxed class. An example allowed here
is $Q=(1-z/2)^{-2}$, with $X=4,\alpha=2,Z=9$.

## Monotone kernel tails

Write $K_m(y)=[z^m](Q(z)/Q(-y)-1)/(z+y)$, where extraction
applies to the whole quotient. Put $a_j=[z^j]Q$ and
$U_m=K_m(-1)=1-\sum_{j=0}^m a_j/X$. Then $\sum_m U_m=\alpha$.
For $0\le\theta\le1$ we claim
$$ K_m(\theta)U_n\ge K_n(\theta)U_m\qquad(m>n).$$

Discard identity factors and order the rest arbitrarily as $f_i$.
Telescoping suffix products gives
$$ K_m(y)=\sum_i w_i(y)[z^m]V_i(z),$$
where for $f_i=1+b_i z$ take
$V_i=Q_{>i}$ and $w_i=b_i/Q_{\ge i}(-y)$, and for
$f_i=(1-d_i z)^{-1}$ take
$V_i=Q_{\ge i}$ and $w_i=d_i/Q_{>i}(-y)$.
Here $Q_{>i}$ denotes the product of factors after $i$.
Each $w_i$ has nonnegative Taylor coefficients and positive value
at $-1$. The ratios $w_i(\theta)/w_i(-1)$ decrease weakly with $i$,
since these ratios are products of factors $f_j(1)/f_j(-\theta)\ge1$
over nested suffixes.

For $i<j$, $V_i=D V_j$ with $D$ a product of nonnegative series.
Write $v_m=[z^m]V_j$ with negative indices zero. The lower triangular
Toeplitz matrix $(v_{r-s})_{r,s\ge0}$ has nonnegative minors of size
two. Indeed this holds for each linear factor by bidiagonality and
each reciprocal factor by positive row and column scaling of the
lower triangular all-ones pattern. Products preserve the property
by Cauchy–Binet on finite leading blocks. Thus
$v_{m-h}v_n\ge v_{n-h}v_m$ for $m>n,\ h\ge0$.
Multiply by $[z^h]D$ and sum to see
$([z^m]V_i)([z^n]V_j)\ge([z^n]V_i)([z^m]V_j)$.
Pairing the terms $i<j$ in the expansion of
$K_m(\theta)U_n-K_n(\theta)U_m$ now proves the claim.

## Transfer bound

Use the columns of [centroid_analytic.md](centroid_analytic.md)
and [centroid_second.md](centroid_second.md), with
$s=p-k$, $x=s/p$, $\theta=x/(2-x)$, $Y=1/Q(-\theta)$,
$r_j=\binom{n+p-1-j}{2p}/\binom{n+p-1}{2p}$ for $0\le j<n-p$,
and $r_j=0$ thereafter.
The weights $\Delta_m=r_m-r_{m+1}$ sum to one and decrease by
Pascal's identity. Their maximum is $\delta=2p/(n+p-1)$.
Thus $R=\sum_j a_j r_j$ satisfies
$$1-R/X=\sum_m\Delta_m U_m\le\delta\alpha.$$
The monotone kernel comparison gives
$$\alpha\sum_m\Delta_m K_m(\theta)
\le (1-R/X)\sum_m K_m(\theta)
=(1-R/X)\frac{XY-1}{1+\theta}.$$
Indeed subtract the left from the right and pair indices $m>n$ to
get summands $(\Delta_n-\Delta_m)(K_m(\theta)U_n-K_n(\theta)U_m)$.
The series converge absolutely by the product hypotheses.

The normalized output after subtracting $(p+k)/(n-k)$ in each
column is bounded by $R g_k/(1/2+\alpha)+E_k$ as in the linked proofs.
The binomial ratios there give
$$0\le g_k\le (1-x/2)Y,\quad
0\le E_k\le\sum_m\Delta_m K_m(\theta).$$
These estimates use the nonnegative expansions of $K_m$ and
$1/Q(-y)$. If $\alpha=0$ the theorem follows from the original
centroid argument. Otherwise put
$$L=\frac{(2-x)XY}{1+2\alpha},\qquad
v=\frac{1-R/X}{\alpha}\in[0,\delta].$$
Convexity of $1/Q(-y)$ on $[0,1]$ gives
$XY\le (1-\theta)X+\theta Z\le(1+\theta)(1+2\alpha)$.
Hence $L\le2$. The normalized column bound is at most
$$(1-\alpha v)L+v\frac{XY-1}{1+\theta}
=L+v\frac{L-(2-x)}2\le 2+\delta x/2.$$
This fits the available budget
$$\frac{2n(n+p)}{n^2-k^2}-\frac{p+k}{n-k}
=2+\frac{s}{n+k}$$
because $s=0$ or $k\le p-1$. This proves sufficiency.

## Necessity for the centroid class

Use a single normalized column $P_k$ from centroid_analytic.md
and add $B z^p$ to make $P(1)=g_k/(1/2+\alpha)>0$. This saturates
the centroid condition since the functional $pP(1)-P'(1)$ does
not change. At fixed $p,k$ let $n$ tend to infinity. Then
$R\to X$ by dominated convergence and $E_k\to0$ by
$0\le E_k\le\delta\sum_m K_m(\theta)$. Thus the rows require
$X g_k/(1/2+\alpha)\le2$. For $k=p$, $g_k=1$, proving the first
test. For $k=1$ let $p$ grow. In
$$g_k=\frac{[y^{p-1}](1+y)^{2p-1}/Q(-y)}{\binom{2p}{p-1}}$$
each fixed coefficient of $1/Q(-y)$ has multiplier tending to $1/2$,
bounded by one, so $g_k\to1/(2Q(-1))$. This proves the second test.
Strict failures give finite violations under the centroid constraint
without establishing the valence of the resulting examples.

Run python3 -B centroid_sharp.py for 3,024 exact rational transfers,
monotone kernel checks, and two strict leading violations in the
relaxed setting. No Lean certification of the theorem is claimed.
