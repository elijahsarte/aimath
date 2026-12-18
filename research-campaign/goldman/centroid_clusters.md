# Large valence with finitely many arbitrary clusters

OpenAI Codex. Informal proof. This extends
[centroid_poisson.md](centroid_poisson.md) from one column to
arbitrary fixed finite counts of initial coefficients and to
narrow clusters with leakage.

Fix $Q$ analytic and zero-free on a neighborhood of the closed
disk, $Q(0)=1$, $\Re(Q'(1)/Q(1))\ge0$. Fix an integer $d\ge1$
and $0<\eta<1$. There exist $p_0$ and $\epsilon>0$ such that
for every $p\ge p_0$ the following holds. Let
$$ F'=P Q/(1-z)^{2p+1},\quad \deg P\le p,\quad F=\sum C_j z^j $$
have an at most $p$-valent primitive $F$. Use the input weights
$$ W_k=(-1)^{p-k}\binom{2p}{p-k} k C_k,\qquad
1\le k\le p,\qquad \sum_k|W_k|=1 $$
after scaling. Assume some $x_1,\ldots,x_d\in[0,1-\eta]$ satisfy
$$ \sum_{k:\min_i|k/p-x_i|>\epsilon}|W_k|\le\epsilon.$$
Then **all Goodman rows hold strictly**. In particular any support
of at most $d$ indices at $k\le(1-\eta)p$ qualifies. Neither the
phases nor the distances between clusters are constrained. A uniform
ratio gain is claimed only for supports bounded away from $k/p=1$
(including all leakage). No effective $p_0$ or $\epsilon$ is given.

## Limiting data and output comparison

Suppose failures exist with $p\to\infty$, $\epsilon\to0$.
The measures $\sum W_k\delta_{k/p}$ and $\sum |W_k|\delta_{k/p}$
converge along a subsequence to $\mu,\nu$ supported on at most
$d$ points in $[0,1-\eta]$ by compactness and the cluster bound.
Write $\mu=\sum_{i=1}^m A_i\delta_{x_i}$ with distinct increasing
$x_i$ and nonzero $A_i$. We have $\nu\ge|\mu|$, $\nu([0,1])=1$.
Put $z_s=(s-1)/(s+1)$, $a_i=(1+x_i)A_i/Q(z_{x_i})$. The
single-column formulas and centroid bound give, passing to limits,
$$ S=\lim P(1),\qquad
 S=0\quad\text{or}\quad
 \Re\left(\sum_i a_i/S\right)\ge1+2\Re(Q'(1)/Q(1)).$$
Indeed the derivative multipliers are uniformly bounded by the
summable series of $1/Q(-y)$ and converge continuously in $k/p$.

Let $n/p\to t\in[1,\infty]$ and write
$$ H(s)=Q(z_s)\left(S+\sum_i\frac{a_i}{s-x_i}\right),\qquad
 B_t(x)=\frac{2t(t+1)}{t^2-x^2},\quad B_\infty(x)=2.$$
The normalized output after removing
$\sum_k (p+k)W_k/(n-k)$ converges to
$H(t)-\sum_i (1+x_i)A_i/(t-x_i)$ by the uniformly summable error
series for $E_k$ in centroid_poisson.md. The removed terms may be
large for exceptional indices near the diagonal. Keep them for
$k/p\le1-\eta/2$ and use the triangle inequality for the rest.
Their costs are at most the corresponding Goodman budgets, since
$(p+k)/(n-k)\le 2n(n+p)/(n^2-k^2)$. All remaining kernels are
bounded and continuous near the limiting supports, giving the
necessary condition for failure
$$ |H(t)|\ge\int B_t(x)\,d\nu(x). \tag{1}$$
If all indices stay uniformly below one, the same condition is
necessary even for ratios tending to one. In particular $m\ge1$
since otherwise $S=0$.

## The phase count with exterior zeros

Use $u=(s^2-1)/4$, $\Re s>0$. Uniformly on compact subsets of
$\Re s\ge0$, $|u|>1/4$, the same calculation as in
centroid_poisson.md yields
$$2u^{1-p}dF/du\to\Phi(s)=(1-1/s)H(s).$$
The column approximation is uniform for $k/p$ bounded away from
one by the contour estimates there. For $k/p\to1$ the expansion
at $y=0$ suffices: on each compact set $|z_s|$ is bounded below
by some $c>0$, so coefficients of $1/((z_s+y)Q(-y))$ are
$O((2/c)^j)$ after reducing $c$ to at most one, while binomial
ratios are bounded by $((p-k)/(p+k))^j$.

Write $N(s)=\prod_i(s-x_i)(S+\sum_i a_i/(s-x_i))$.
For $T>0$, let $R=(1+T^2)/4$ and $\mathcal A_T$ denote the
right-half-plane arc $u=R e^{i\theta}$, $-\pi\le\theta\le\pi$,
oriented from $-iT$ to $iT$. Exclude the finitely many radii
with zeros of $N$ on the arc. Let $e$ count zeros of $N$ in
$\Re s>0$, $|u|>R$, with multiplicity. We claim
$$ \Delta_{\mathcal A_T}\arg\Phi\le-2\pi e. \tag{2}$$
Use the strip setup of centroid_poisson.md with a constant of
integration chosen at a positive $u_*\in(1/4,R)$ and define
$V_p=2p(F-F(z_{s_*}))/u^p$. The uniform convergence to $\Phi$
holds on a narrow closed strip around the arc and around all
exterior zeros, by the same integral estimate with a finite upper
bound on $|u|$. On the strip take a continuous log of $\Phi$.
Write $b_-,b_+$ for its endpoint imaginary parts. If (2) fails
choose $b_-<b<b_++2\pi e$. Use the same shifted disks as in
centroid_poisson.md with centers based at
$$ \xi_j=i(-\pi+2\pi j/p),\qquad 0\le j\le p-e.$$
The first and last disks have positive margins in the strip
by the strict inequalities, and the same Rouché proof gives
$p-e+1$ preimages of $2p(F-F(z_{s_*}))=(-R)^p e^{ib}$.
In disjoint small disks at the exterior zeros the equation
$V_p-(-R/u)^p e^{ib}=0$ has another $e$ preimages counted
with multiplicity, by uniform convergence. These disks are
separated from the strip disks for large $p$. Even if some
solutions are multiple, perturb the target slightly to a regular
value while preserving the total in these disks by Rouché. This
contradicts valence. This exterior correction is essential when
the numerator zeros need not lie on the real axis.

## Removing the right-half-plane zeros

Let $y_1,\ldots,y_q$ be the zeros of $N$ in $\Re s>0$, with
multiplicity. We first have $q\le m-1$. Indeed if $q=m$, then
$N$ has degree $m$ and all its zeros have positive real part.
For small $T$ the change of argument of $s-y$ on the arc is
$2\pi+o(1)$ for each interior zero and $o(1)$ for each exterior
zero. This follows by closing the arc with the imaginary segment
whose variation tends to zero, and also handles zeros at
$|u|=1/4$ in the interior for positive $T$. The change for $s$
is $\pi$. Using
$$ \Phi(s)=\frac{(s-1)Q(z_s)N(s)}{s\prod_i(s-x_i)},$$
and a logarithm of $Q(z_s)$, the change plus $2\pi e$ tends to
$2\pi(1+q-m)-\pi+\pi\mathbf1_{x_1=0}>0$, contrary to (2).

Put $r=m-1-q$ and define
$$ A(v)=v^r\prod_{j=1}^q(v-y_j^2),\quad
 D(v)=\prod_{i=1}^m(v-x_i^2),\qquad
 f(s)=\frac{H(s)}{2s(s+1)}\frac{D(s^2)}{A(s^2)}.$$
All singularities and zeros in the open right half-plane cancel,
including a possible zero of $N$ at 1. Its logarithm has bounded
imaginary part by factorization after cancellation (all remaining
linear factors have zeros in the closed left half-plane).
Moreover
$$ \Phi(s)=2(s^2-1) f(s) A(s^2)/D(s^2).$$
Along the arc $s^2=1+4Re^{i\theta}$, each factor from $D$,
the root factor $s^2-1$, and the $r$ zero factors in $A$ winds
once. Of the other $q$ factors, precisely $q-e$ wind once.
Thus (2) gives the phase inequality
$\Im\log f(iT)-\Im\log f(-iT)\le0$ for almost every $T>0$.
The differentiated Poisson formula from centroid_poisson.md
shows $|f(t)|$ is nonincreasing for real $t>0$, with strictly
negative logarithmic derivative everywhere unless it is constant
in modulus along this ray.

## Partial fractions and strictness

Write $A(v)/D(v)=\sum_i c_i/(v-x_i^2)$. For $x_i>0$, taking
residues in the definition of $f$ gives $f(x_i)c_i=A_i$. At
$x_1=0$, the product $f(s)A(s^2)/D(s^2)$ has leading coefficient
$A_1/(2s^2)$. If $c_1=0$, this would require a pole of $f$ at
zero and the corresponding fraction is simply absent. If
$c_1\ne0$, then $f(0)c_1=A_1/2$. Hence
$$ |H(t)|\le\sum_{i:x_i>0}|A_i| B_t(x_i)
+\frac12\mathbf1_{x_1=0}|A_1| B_t(0)
\le\int B_t\,d\nu.$$
This also holds at infinity by limits. Equality in (1) therefore
requires no zero node and constant modulus of $f$ on the positive
ray. It also requires all $c_i$ to have one phase since the
partial fractions at $t\ge1$ have positive denominators (at
infinity use $v A(v)/D(v)$). As $\sum c_i=1$, they are positive.
The rational function $A/D$ consequently has a simple zero
strictly between each pair of poles, by monotonicity and its
one-sided limits there. Thus $r=0$, $q=m-1$ and
$x_j<y_j<x_{j+1}$.

Now $f$ has constant nonzero modulus on the positive ray. At
infinity this requires $S\ne0$ and at zero it forces the last
zero of $N$ to be zero. Comparing the coefficient of $s^{m-1}$
in $N$ gives
$$ \sum_i a_i/S=\sum_i x_i-\sum_j y_j\le x_m<1,$$
contradicting the centroid estimate. This excludes (1) and
proves the theorem.

The proof is informal. centroid_clusters.py checks exact
partial-fraction normalization and boundary cases only.
