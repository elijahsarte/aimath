# A product extension of the boundary centroid test

OpenAI Codex. Informal proof with exact Python controls.

Let $F(0)=0$ be analytic and at most $p$-valent in the open unit disk,
$p\ge1$, with
$$F'=\frac{A}{(1-z)^{2p+1}},\quad A=QP,\quad \deg P\le p,\qquad
Q=\prod_i(1+b_i z),\quad 0\le b_i<1.$$
There is no bound on the number of factors or any phase restriction on
$P$. Put $\alpha=\sum b_i/(1+b_i)$. **All Goodman rows follow** if
$$Q(1)\le2,\qquad 2\alpha (Q(1)/Q(-1)-2)\le1.$$
This includes $\alpha\le1/\sqrt8$. Indeed with $u_i=b_i/(1+b_i)$
the two quantities $Q(1)$ and $Q(1)/Q(-1)$ are products of
$(1-u_i)^{-1}$ and $(1-2u_i)^{-1}$ respectively, bounded above by
$(1-\alpha)^{-1}$ and $(1-2\alpha)^{-1}$ in this range.
The single-factor cutoff is $b\le(1+\sqrt8)/7$. These are sufficient
conditions only. The denominator pole can be rotated.

## The local constraint

Write $U=A(1)$ and $L=pU-A'(1)$. As in [centroid.md](centroid.md),
valence forces $\Re(L/U)\ge1/2$ whenever $U\ne0$. Here the transformed
primitive $G(w)=F(1-1/w)$ can have negative powers and a logarithm.
Its derivative is $w^{2p-1}A(1-1/w)$. Integrating the finite Laurent
series in the right half-plane gives the same leading terms
$$G(w)=\frac{U}{2p}w^{2p}-\frac{A'(1)}{2p-1}w^{2p-1}
+O(|w|^{2p-2}+\log |w|).$$
If $c=A'(1)/((2p-1)U)$ had real part greater than $1/2$, take
disjoint disks of fixed radius less than $\Re c-1/2$ around
$c+T\omega$ for $\omega^{2p}=i^{2p}$ with $\Re\omega\ge0$ and large $T$.
On each boundary the difference between $G$ and
$U(w-c)^{2p}/(2p)$ is $o(T^{2p-1})$, whereas the latter polynomial
differs from $U(iT)^{2p}/(2p)$ by magnitude at least a positive
constant times $T^{2p-1}$ by factorization. Rouché gives at least
$p+1$ distinct preimages in $\Re w>1/2$, a contradiction.
Consequently $(1/2+\alpha)|U|\le |L+\alpha U|$, also true for $U=0$.

## Positive tail decomposition

Use the notation of centroid.md,
$d=2p+1$, $s=p-k$, $W_k=(-1)^s\binom{2p}s k C_k$ where
$F=\sum C_jz^j$, and $q=(p+k)/(2p)$. For a column whose initial
derivative is $z^{k-1}\bmod z^p$, truncate $z^{k-1}(1-z)^d/Q(z)$
below degree $p$ and multiply by $Q$. The resulting numerator is
$$A_k(z)=(-1)^s z^p [y^s]\frac{(1+y)^d Q(z)}{(z+y)Q(-y)}.$$
Expand in $y$ first to see the truncation. Divide this column by
$(-1)^s\binom{2p}s$ and denote it by $N_k$. All possible numerators
are $\sum_k W_k N_k+B z^p Q$ for one free scalar $B$.

Use the identity
$$\frac{Q(z)/Q(-y)-1}{z+y}
=\sum_i b_i\frac{Q_{>i}(z)}{Q_{\ge i}(-y)},$$
obtained by telescoping suffix products in the given order.
Thus $N_k$ equals its $Q=1$ version plus $z^p T_k(z)$ where $T_k$
is a nonnegative combination of suffix products $Q_{>i}(z)$,
with weights $b_i[y^s](1+y)^d/Q_{\ge i}(-y)$ divided by $\binom{2p}s$.
In particular
$$J=N_k(1)=1+T_k(1)=Q(1)
\frac{[y^s](1+y)^{2p}/Q(-y)}{\binom{2p}s},\qquad
0\le M=T_k'(1)\le\alpha(J-1).$$
Here $J,M,q$ depend on $k$. The functional $L+\alpha U$ kills the
free term, so the original column identities give
$$(1/2+\alpha)|U|\le\sum_k(q+\alpha J-M)|W_k|.$$
Every multiplier is nonnegative by the estimate on $M$.

## The output row

For $n>p$ let $h=\binom{n+p-1}{2p}$,
$r_j=\binom{n+p-1-j}{2p}/h$ for $j<n-p$ and zero thereafter.
Define $r(S)=\sum_j r_j [z^j]S$ and $R=r(Q)/Q(1)$.
The normalized coefficients of a product of these factors are the
distribution of the sum of independent Bernoulli variables with
success probabilities $u_i$. Since $r_j$ decreases, each suffix has
normalized average at least $R$. Also
$1-r_j\le 2pj/(n+p-1)$ by a union bound on hitting any of $2p$
marked items in $j$ draws without replacement when $j\le n+p-1$
(and trivially beyond). Thus
$$R T_k(1)\le r(T_k)\le T_k(1),\qquad 1-R\le2p\alpha/(n+p-1).$$
The normalized output of $z^p S(z)$ in $n C_n/h$ is $r(S)$.
Eliminate $B$ using $U$ and use the $Q=1$ output from centroid.md:
$$\frac{n C_n}h=RU+\sum_k W_k
\left(\frac{p+k}{n-k}+1-R+r(T_k)-R T_k(1)\right).$$
The parenthesis lies between $(p+k)/(n-k)$ and that number plus
$(1-R)J$. Bounding $U$ and dropping $-M$ now gives a column majorant
$$\frac{p+k}{n-k}+2q+
\frac{2\alpha+1-R}{1+2\alpha}(J-2q).$$

Set $x=s/p$. The ratio $\binom{2p}{s-j}/\binom{2p}s$ is at most
$x^j$ by the consecutive factors, so $J\le Q(1)/Q(-x)$.
This last function is convex on $[0,1]$ by its nonnegative series.
The endpoint assumptions yield $2\alpha(J-2)\le x$, hence
$2\alpha(J-2q)\le(1+2\alpha)x$.
For $s=0$, $J\le2=2q$. For $s>0$ the last term of the majorant
is at most $x(1+p/(n+p-1))$ using the bound on $1-R$
(the case $\alpha=0$ gives zero). This fits the exact available gap
$$\frac{2n(n+p)}{n^2-k^2}-\frac{p+k}{n-k}-2q
=x\left(1+\frac{p}{n+k}\right),$$
since $k\le p-1$ here. Multiplying by $h|W_k|/n$ gives precisely
the Goodman column bound as in centroid.md.

Run python3 -B centroid_product.py for 10,920 exact transfers
including factors of total degree ten. These tests check the
algebraic bounds. Valence is an analytic hypothesis and the proof
is informal. Unrestricted complex additional factors can destroy the
nonnegative suffix decomposition and remain outside this argument.
