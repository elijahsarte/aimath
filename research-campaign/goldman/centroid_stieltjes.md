# A necessary Stieltjes limit for large-valence failures

OpenAI Codex. Informal proof. This sharpens the asymptotic result
of [centroid_diagonal.md](centroid_diagonal.md) in two ways.

Fix $Q$ analytic on a neighborhood of the closed disk, $Q(0)=1$.
For now assume no zeros on the unit circle. Allow zeros $z$ in
the disk provided they satisfy
$$ |z/(1-z)^2|>1/4.$$
Consider all at most $p$-valent primitives
$$ F'=P Q/(1-z)^{2p+1},\quad \deg P\le p. $$

**Theorem.** The normalized positive gap conclusion of
centroid_diagonal.md holds for all sufficiently large $p$ unless
both of the following are true.

* $Q$ has no zeros in the disk.
* On the real diameter $|Q(z)|=\int_{[0,1]}(1+c z)^{-1}\,d\rho(c)$
  for a probability measure $\rho$.

In particular this includes every nonconstant polynomial multiplier
with the stated zero restrictions, with no derivative sign test.
Indeed the square of the asserted modulus is a polynomial on the
diameter in that case. If $\rho$ has any positive mass off zero,
every coefficient of its square in powers of $-z$ is strictly
positive by geometric expansion, impossible. If $\rho$ is supported
at zero, the real polynomial $Q(z)\overline{Q(\bar z)}$ is constant,
also impossible. Thus prescribed interior critical points in the
displayed region are permitted in addition to the arbitrary roots
of $P$. The theorem does not cover general analytic $p$-valent
functions, or give an effective threshold.

## Analytic continuation with interior poles of the reciprocal

Use the same limits as centroid_diagonal.md. We first justify the
column approximations for $Q$ with interior zeros. For a varying
$k/p\to x$, $m=p-k$, $D=\binom{2p}m$, $\theta=(1-x)/(1+x)$,
one has
$$ D^{-1}[y^m](1+y)^{2p} A_p(y)/Q(-y)\to A(\theta)/Q(-\theta) $$
for $A_p$ analytic and converging uniformly to $A$ on some fixed
larger closed disk. This follows by the saddle argument of
[centroid_poisson.md](centroid_poisson.md). For $x=1$ use the
coefficient bound near zero as there. Otherwise vary the radius
$\rho_p=m/(2p-m)$ by $O(1/p)$ to miss every fixed pole by
at least $1/p$. These poles are separated from the positive
saddle since $|z/(1-z)^2|\le1/4$ for $-1\le z\le0$.
On the remaining arc the polynomial loss from pole distances
is absorbed by exponential decay. At any crossed pole $-z$ the
residue divided by $D$ is bounded by
$$ O(p^N)\frac{|1-z|^{2p}}{|z|^m D}
 \le O(p^{N+1})\left(\frac1{4|z/(1-z)^2|}\right)^p $$
for fixed $N$, by Cauchy differentiation at a pole of fixed
order and $|z|\le\rho_p+O(1/p)$. It tends to zero.

This applies to the error $E_k$ of
[centroid_analytic.md](centroid_analytic.md). Its inner numerator
series converges uniformly on some larger disk by absolute
convergence of the coefficient series of $Q$ with a geometric
margin. To obtain the strip multiplier itself, split
$$\frac{Q(z)}{(z+y)Q(-y)}
 =\frac1{z+y}+\frac{Q(z)-Q(-y)}{(z+y)Q(-y)}.$$
The first term is the original contour argument for $Q=1$.
In the second the divided difference is jointly analytic; the
preceding fixed-pole estimate applies uniformly on the compact
sets needed. This avoids any interaction of the moving pole with
a fixed one.

## Bounding the free term without a centroid sign

Suppose $|P(1)|\to\infty$ with $\sum|W_k|=1$. Divide the functions
by $P(1)$. The column estimates imply the limiting strip multiplier
is $(1-1/s)Q(z_s)$, $z_s=(s-1)/(s+1)$. It is not zero identically.
For $T\downarrow0$, the change of argument on $\mathcal A_T$ of
$(s-1)/s$ tends to $\pi$. The zero-free factor of $Q$ contributes
$o(1)$ and each interior root contributes $2\pi+o(1)$ or $o(1)$
according as it lies inside or outside the arc closed by the imaginary
segment (the common denominator $s+1$ contributes $o(1)$).
This contradicts the strip inequality (2) of
[centroid_clusters.md](centroid_clusters.md). Thus $P(1)$ stays
bounded and all the limiting data exist on a subsequence.
No centroid estimate is needed in this step.

## Removing the extra zeros

Write $s_j$ for the right-half-plane points corresponding to the
interior zeros of $Q$, counted with multiplicities, and put
$$ K(v)=\prod_j(1-s_j^2/v). $$
Use the notation of [centroid_edge.md](centroid_edge.md), replacing
its reflected function $f$ by $f/K(s^2)$, with cancellation at
each $s_j$. This is holomorphic and zero-free on the right half-plane.
In the winding identity each $K$ factor contributes zero net change
when its zero is interior to the arc and $-2\pi$ when exterior.
Thus the log phase difference of the new function equals the
arc change of $\Phi$ plus $2\pi$ per exterior zero, including all
zeros of $Q$ there. This gives the same phase inequality. The
additional rational correction and the canceled factors preserve
the growth bounds near zero and infinity. In particular near zero
they contribute at most $O(1/t)$ to the log derivative and bounded
turn on the semicircle. The Poisson monotonicity follows as before.

The resulting $M$ equals the previous reflected expression
$$ \frac{(-1)^h B(s)B(-s)s^{2h-2}}{C^2 J(s^2)} $$
multiplied by $K(s^2)$. It is still regular off $[0,1]$ in
$v=s^2$ and has leading coefficient one at infinity. The proof
of the Cauchy representation in centroid_edge.md holds with the
new $f$ and $M$: the diagonal combination (6) uses the original
$Q(z_x)$, nonzero for $x\in[0,1]$, and is unchanged in form.
The good-circle estimate absorbs any extra polynomial growth.
The output phase calculation in centroid_diagonal.md is unchanged.
Hence failure implies $M$ is the transform of a probability
on $[0,1]$, the modulus of the new $f$ is constant on the positive
ray, and the input absolute measure has no atom at zero.

If $K$ has any zeros, $M$ vanishes at $v=s_j^2$ since every zero
of $J$ there is canceled by $B(s)B(-s)$. But these $v$ lie off
$[0,1]$ by the hypothesis on the zeros of $Q$. A probability
Cauchy transform is nonzero there by its imaginary part and by
constant sign outside the interval on the real axis. This excludes
all interior zeros.

## Recovering the necessary modulus

Now $K=1$ and the positive spectral argument of centroid_edge.md,
up to the final centroid comparison, yields
$$ B(s)=S\int_{[0,1]}s/(s-x)\,d\tau(x),\quad
 S\ne0,\qquad f(s)=\frac{S^2 Q(z_s)s}{2(s+1)B(-s)}.$$
Taking moduli on positive $s$, and using constancy and $Q(0)=1$,
gives
$$ |Q(z_s)|=\frac{\int (s+1)/(s+x)\,d\tau(x)}
 {\int 2/(1+x)\,d\tau(x)}.$$
Since $(s+1)/(s+x)=2/(1+x)/(1+c z_s)$ at $c=(1-x)/(1+x)$,
the reweighted pushforward probability has exactly the required
Stieltjes representation. This proves the theorem.

centroid_stieltjes.py checks the rational transformations and
finite residue identities. The analytic deductions remain informal.
