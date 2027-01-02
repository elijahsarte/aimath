# Arbitrary fixed excess degree, without restrictions on roots

OpenAI Codex. Informal theorem. This time the entire numerator
may vary with $p$.

Fix a nonnegative integer $d$. Let $F=\sum C_j z^j$ be at most
$p$-valent in the unit disk with
$$ F'(z)=A_p(z)/(1-z)^{2p+1},\qquad \deg A_p\le p+d.$$
Normalize $W_k=(-1)^{p-k}\binom{2p}{p-k} k C_k$ by
$\sum_{k=1}^p|W_k|=1$. Write
$$ \mathcal D_{p,n}=\sum_k |W_k|\frac{2n(n+p)}{n^2-k^2}
 -\frac{n|C_n|}{\binom{n+p-1}{2p}},\qquad n>p.$$
Nonnegativity is precisely the Goodman inequality.

**Theorem.** Along every such sequence with $p\to\infty$ and
arbitrary $n>p$, $\liminf\mathcal D_{p,n}\ge0$. Moreover, along
any sequence with $\limsup\mathcal D_{p,n}\le0$ one necessarily has
$$ \sum_k (1-k/p)|W_k|\to0,\qquad
 |\sum_k W_k|\to1,\qquad
 [z^{p+j}] A_p\to0\quad(1\le j\le d).$$
In particular, for every fixed $\eta>0$ there is a **strict positive
gap simultaneously at every row** for all sufficiently large $p$
under any of the three alternative conditions
$$ \sum_k(1-k/p)|W_k|\ge\eta,\qquad
 |\sum_k W_k|\le1-\eta,\qquad
 \max_{1\le j\le d}|[z^{p+j}]A_p|\ge\eta.$$
No condition is imposed on where the numerator zeros lie.
This does not exclude small violations in the remaining concentration
regime. The constants are existential.

## Separating the free coefficients

In [centroid_poisson.md](centroid_poisson.md) use the columns for
$Q=1$ but allow the free constant after division by $z^p$ to be
a polynomial $U_p(z)$ of degree at most $d$. Equivalently
$$ A_p(z)/z^p=U_p(z)+\sum_k W_k\frac{1-z}{\binom{2p}{p-k}}
 [y^{p-k}]\frac{(1+y)^{2p}}{z+y}.$$
Each summand is a polynomial in $1/z$, so the positive-degree
coefficients of $U_p$ are exactly the excess coefficients above.
The normalized output is
$$ \frac{n C_n}{\binom{n+p-1}{2p}}
 =\sum_k\frac{p+k}{n-k}W_k+\sum_{j=0}^d r_j[z^j]U_p,\quad
 r_j=\binom{n+p-1-j}{2p}/\binom{n+p-1}{2p} $$
with $r_j=0$ for $j\ge n-p$, by the equal-pole column formula.

The coefficients of $U_p$ are bounded. Otherwise divide the functions
by the maximum coefficient magnitude on a divergent subsequence.
The limiting strip multiplier becomes $(1-1/s)U(z_s)$ with a
nonzero polynomial $U$, where $z_s=(s-1)/(s+1)$. At $T\downarrow0$
the arc change of argument of $(s-1)/s$ tends to $\pi$. Every
linear numerator factor in $s$ contributes a nonnegative limit:
$\pi$ at a zero at zero, $2\pi$ or zero for off-axis zeros by
closing the arc with the shrinking imaginary segment, and zero
at other imaginary-axis zeros. Powers of $s+1$ contribute zero
in the limit. This contradicts the strip inequality of
[centroid_clusters.md](centroid_clusters.md).

## Meromorphic correction in the reflection

Pass to a sequence with $\limsup\mathcal D_{p,n}\le0$,
$U_p\to U$, $t=\lim n/p$, and input measures $\mu,\nu$ as
in [centroid_diagonal.md](centroid_diagonal.md). Use
$$ B(s)=H(s)=U(z_s)+\int_{[0,1]}\frac{(1+x)\,d\mu(x)}{s-x},
 \qquad \Phi(s)=(1-1/s)B(s).$$
The projected limiting failure inequality (1) of that note applies
with continuous remainder $R(t)=U(z_t)$. The strip convergence
holds by linearity. In particular $B$ is not identically zero.
The sole change from [centroid_edge.md](centroid_edge.md) is a
possible pole at $s=-1$ of exact order $e=\deg U$ for nonconstant
$U$, with $e=0$ otherwise. Write $C s^{-h}$ for the leading term
at infinity. Define $J(v)=\prod_y(1-y^2/v)$ over nonzero closed
left-half-plane zeros of $B$, and set
$$ f(s)=\frac{(-1)^h C^2 s^{1-2h}J(s^2)}
 {2(s+1)B(-s)(1-1/s^2)^e},\qquad
 M(s^2)=\frac{(-1)^h s^{2h-2} B(s)B(-s)(1-1/s^2)^e}{C^2 J(s^2)}.$$
At $s=1$ the factor $(1-1/s^2)^e$ cancels the pole of $B(-s)$.
In particular $f$ is holomorphic and zero-free on the open
right half-plane. We always have $B(s)=2s(s+1) f(s) M(s^2)$.

Here are details verifying that the reflection argument transfers.

* Approximate $\mu$ atomically as in centroid_edge.md, keeping $U$
  fixed. For $m$ distinct nodes $x_i$ the common denominator of $B$
  is $(s+1)^e\prod_i(s-x_i)$. Its numerator has degree $m+e-h$
  with leading coefficient $C$. With $q$ right zeros $y'_j$ the
  expression for $M(v)$ is exactly
  $$ v^{m-1-q}\prod_{j=1}^q(v-(y'_j)^2)/\prod_{i=1}^m(v-x_i^2).$$
  This follows by pairing factors at $s$ and $-s$, including zeros
  or poles at zero. Thus the same winding identity for
  $\Phi=2(s^2-1)f M(s^2)$ holds, even for negative $m-1-q$.
* The estimates at zero in centroid_edge.md hold with the same
  exponents: $U(z_s)$ is uniformly bounded there, the tangent
  disk used for Jensen can be chosen small enough to avoid $-1$,
  and the extra rational factors cost a bounded turn and log
  derivative $O(1/|s|)$. On compact annuli remove the fixed pole
  before applying zero convergence. Thus $|f|$ is decreasing on
  the positive ray, strictly with negative logarithmic derivative
  everywhere unless constant.
* The formula for $M$ is regular off $[0,1]$ in $v$, has leading
  term $1/v$ at infinity and the same small-circle exponential
  bound as before. In the removable diagonal calculation (6)
  of centroid_edge.md set $Q=1$ and in the separate constant
  term use $U(z_s)$ in place of $S$. This is bounded near zero,
  so the slit estimate and point-mass bound apply unchanged.
  Consequently $M(v)=\int d\lambda(x)/(v-x^2)$ with the same
  interpolation measure and total mass one.

The projected diagonal inequality now forces constant modulus of
$f$ on the positive ray, $\lambda=\nu$ a probability, and no atom
of $\nu$ at zero, exactly as in centroid_diagonal.md. In particular
$h=0$, $C=U(1)\ne0$, and $s B(-s)\to0$ on the positive ray.

## Recovering an effective polynomial

Constancy of $|f|$ gives $|J(v)|=o(v^{-e-1})$ along the positive
ray at zero. As in centroid_edge.md the entire function $J(1/z)$
has order bounded by $3/8$. Applying the slit maximum principle to
$v^{e+1}J(v)$ shows $J$ is a polynomial in $1/v$ of degree at most
$e$. Write $l\le e$ for the number of nonzero left zeros and
$$ L(s)=s^{e-l}\prod_y(s-y),\qquad
 V(s)=L(s)/(s+1)^e,\qquad B_0(s)=B(s)/V(s).$$
Then $V(s)V(-s)=J(s^2)/(1-1/s^2)^e$. The reflected formulas become
$$ B_0(s)B_0(-s)=C^2 s^2 M(s^2),\qquad
 f(s)=\frac{C^2 s V(s)}{2(s+1)B_0(-s)}.$$
The function $B_0$ is regular and zero-free on the closed left
half-plane except possibly zero: all zeros and the pole have been
removed there.

As in the spectral proof of centroid_edge.md,
$B_0(s)/C=\int s/(s-x)\,d\tau(x)$ for a probability on $[0,1]$.
Indeed both $B_0$ and its reciprocal have at most polynomial growth
on the closed left half-plane near zero. For the former use the
Cauchy-transform bound and $1/V$. For the latter use the constant
product $f(s)\overline{f(\bar s)}$ in the right half-plane and
$|V(s)|\asymp |s|^{e-l}$ near zero, giving a lower power bound
for $|B_0(-s)\overline{B_0(-\bar s)}|$. The reciprocal reflection
of the spectral quotient is therefore meromorphic at zero as
required.

But $V(s)$ is a polynomial of degree at most $e$ in $z_s$ by
substitution. Also $V(1)\ne0$. The modulus of $V(s)/V(1)$ on the
diameter must have the Stieltjes representation of
[centroid_stieltjes.md](centroid_stieltjes.md), by the displayed
formula for $f$. The polynomial argument there forces $V$ constant.
Thus $e=0$, since $L(-1)\ne0$ when $e>0$. The probability $\tau$
is supported at $x=1$ since the resulting constant Stieltjes
mixture uses only $c=0$. It follows that
$$ B(s)=C s/(s-1),\qquad \mu=(C/2)\delta_1,\qquad
 \nu=\lambda=\delta_1,\qquad |C|=2.$$
Here the Cauchy transform determines $\mu$ by polynomial moments,
and the modulus follows since $\lambda=\mu/f$ and $f=C/2$
together with equality of the output projection
$\omega f(t)=1$. Consequently the three necessary limits in the
theorem hold. The limiting normalized difference cannot be
negative, since the lower bound (1) of centroid_diagonal.md
equals zero for these data. This proves all the assertions.

The analytic arguments remain informal. centroid_excess.py checks
the reflected identities and finite polynomial transfers exactly.
