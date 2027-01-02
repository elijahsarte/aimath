# Complex analytic perturbations at a boundary pole

OpenAI Codex. Informal all-order proof and exact Gaussian rational tests.

Let $F(0)=0$ be analytic and at most $p$-valent in the open disk. Take
$$F'=\frac{P Q}{(1-z)^{2p+1}},\quad \deg P\le p,\qquad
Q=1+\sum_{\ell\ge1}a_\ell z^\ell$$
where $Q$ is analytic on a neighborhood of the closed disk. Define
$\beta=\sum_{\ell\ge1}|a_\ell|$ and $u=\Re(Q'(1)/Q(1))$.
Then **all Goodman rows hold** under the sufficient conditions
$$2u\ge\beta,\qquad \frac1{1+2u}+3\beta\le2.$$
Here $Q(1)\ne0$ is understood. The conditions imply $\beta<2/3$.
For instance $Q=1+i z^m/2$ works for all $m\ge3$, since $u=m/5$.
One may also take $Q=1+z/(4-2z)$, with $\beta=1/2$ and $u=2/3$.

## Eliminating the last coefficient

Use $s=p-k$, $x=s/p$, $q=1-x/2$, $d=2p+1$, $D=\binom{2p}s$,
$W_k=(-1)^s D k C_k$ and $h=\binom{n+p-1}{2p}$ as in
[centroid_product.md](centroid_product.md). The same local Rouché
argument applies to $P Q$ analytic at 1. In the coordinate $w=1/(1-z)$,
the derivative admits a convergent Laurent expansion at infinity,
so the integrated tail beyond the log is a constant plus $O(1/w)$
in the exterior right half-plane. Thus
$$(1/2+u)|P(1)|\le|pP(1)-P'(1)|.$$
Indeed for $P(1)\ne0$ divide the local centroid inequality by the
leading value and take real parts, and otherwise the estimate is automatic.

Define a polynomial column
$$P_k(z)=\frac{z^p}{D}[y^s]\frac{(1+y)^d}{(z+y)Q(-y)}$$
by expanding in $y$ first. Truncation as in the product argument gives
$P=\sum_k W_k P_k+B z^p$. Differentiate the column to get
$$g_k=pP_k(1)-P_k'(1)=
\frac1D[y^s]\frac{(1+y)^{2p-1}}{Q(-y)}.$$
The coefficient absolute majorant for $1/Q(-y)$ evaluated at $x$
is at most $1/(1-x\beta)$ by the geometric series. The ratios
$\binom{2p-1}{s-j}/D$ are at most $q x^j$, by consecutive factors.
Since the free term cancels,
$$(1/2+u)|P(1)|\le\sum_k\frac{q}{1-x\beta}|W_k|.$$

## The cancellation in the tail

As before put $r_j=\binom{n+p-1-j}{2p}/h$ for $0\le j<n-p$ and
zero thereafter. Write $R=\sum_{j\ge0}r_j a_j$ with $a_0=1$,
$A=\sum_{\ell\ge1}(1-r_\ell)|a_\ell|$. Thus $|R|\le1+\beta-A$.
We claim
$$\frac{n C_n}{h}= R P(1)+\sum_k W_k\left(\frac{p+k}{n-k}+E_k\right),$$
where
$$E_k=\frac1D[y^s]\frac{(1+y)^{2p}}{Q(-y)}
\sum_{\ell\ge1} a_\ell\sum_{i=0}^{\ell-1}(-y)^i
(r_{\ell-1-i}-r_{\ell-i}).$$
To see this, subtract $R P(1)$ to cancel the free term and use the
$Q=1$ column of [centroid.md](centroid.md). The extra terms in the
numerator $Q(z)P_k(z)$ use
$(Q(z)-Q(-y))/(z+y)$, whose coefficient multiplying $a_\ell$ is
$\sum_{i=0}^{\ell-1}(-y)^i z^{\ell-1-i}$. Each $z^{p+j}$ contributes
$r_j$ to the normalized row. Including the change from subtracting
$1$ in the original column to subtracting $R P_k(1)$ now gives the factor
$$(-y)^\ell-r_\ell+
(1+y)\sum_{i=0}^{\ell-1}(-y)^i r_{\ell-1-i}
=\sum_{i=0}^{\ell-1}(-y)^i(r_{\ell-1-i}-r_{\ell-i}).$$
These differences are nonnegative and sum to $1-r_\ell$. Using
$\binom{2p}{s-j}/D\le x^j$ therefore gives $|E_k|\le A/(1-x\beta)$.

## Two scalar endpoints

Beyond $(p+k)/(n-k)$ the column majorant is at most
$$\frac{(1+\beta-A)(2-x)/(1+2u)+A}{1-x\beta}\le2.$$
After clearing the positive denominator the inequality is affine in
$x$. At $x=0$ it follows from $2u\ge\beta$ and $\beta\le2$, by checking
$A=0,\beta$. At $x=1$ the worst choice is $A=\beta$ and the second
hypothesis suffices. Since
$$\frac{2n(n+p)}{n^2-k^2}-\frac{p+k}{n-k}
=1+\frac{n+p}{n+k}\ge2,$$
the Goodman bound follows on multiplying by $h|W_k|/n$ and summing.

Run python3 -B centroid_analytic.py for 2,160 exact Gaussian rational
transfer checks. The valence premise and analytic proof remain informal.
