# A second pole arbitrarily close to the disk

OpenAI Codex. Informal proof with exact rational checks.

Suppose $F$ analytic and at most $p$-valent in the disk, $F(0)=0$,
$$ F'(z)=\frac{P(z)H(z)}{(1-z)^{2p+1}(1-cz)},\quad
\deg P\le p,\quad H=\prod_i(1+b_i z),\quad
0\le b_i<1,\quad 0\le c<1.$$
If $Z=H(1)/H(-1)\le2$ then **all Goodman rows hold**. This permits
one factor $b\le1/3$ or any number of factors with the stated
ratio bound. The second pole $1/c$ can approach 1. No smallness
of the total coefficient sum of $Q=H/(1-cz)$ is assumed.

## Convex combinations of truncated coefficients

Use the identities of [centroid_analytic.md](centroid_analytic.md)
for $Q$. Those identities and the centroid inequality only require
analyticity through the boundary and $Q(0)=1$, $Q(1)\ne0$.
Set $X=H(1)$, $\alpha=H'(1)/X$, $u=\alpha+c/(1-c)$.
For the column $1\le k\le p$, put
$$s=p-k,\quad x=s/p,\quad t=1-x,\quad
\theta=x/(2-x),\quad Y=1/H(-\theta).$$
For $j\ge0$, both
$\binom{2p}{s-j}/\binom{2p}s$ and
$\binom{2p-1}{s-j}/\binom{2p-1}s$
are bounded by $\theta^j$ by consecutive factors. The first use of
this sharper estimate gives
$$0\le g_k\le (1-x/2)(1+c\theta)Y$$
since $1/Q(-y)=(1+cy)/H(-y)$ has nonnegative coefficients.

Write $a_j=[z^j]Q$, $R_m=\sum_{j=0}^m a_j$. Then $R$ is the
average of $R_m$ with nonnegative weights $r_m-r_{m+1}$ summing
to one. Likewise $E_k$ is the same average of
$$\frac{[y^s](1+y)^{2p} K_m(y)}{\binom{2p}s},\qquad
K_m(y)=[z^m]\frac{Q(z)/Q(-y)-1}{z+y}
=\frac{\sum_{i\ge0}a_{m+1+i}(-y)^i}{Q(-y)}.$$
This is just regrouping the consecutive differences in the output
formula. The kernel has nonnegative coefficients. Indeed it equals
$$\frac{c}{1-cz}+\frac{1+cy}{1-cz}
  \frac{H(z)/H(-y)-1}{z+y},$$
whose last term has the positive suffix expansion from
[centroid_product.md](centroid_product.md).

The sharp binomial estimate bounds each normalized coefficient by
$K_m(\theta)$. Write $H(z)=\sum h_jz^j$.
The contribution of $h_j$ to $K_m(\theta)/Y$ is
$h_j c^{m+1-j}$ if $j\le m$, and
$h_j(-\theta)^{j-m-1}$ if $j>m$ by summing the geometric tail.
Consequently
$$0\le K_m(\theta)\le Y(X-(1-c)R_m),\qquad
0\le E_k\le Y(X-(1-c)R).$$

## Scalar closure

As in the analytic argument, it suffices to bound
$R g_k/(1/2+u)+E_k$ by 2. The above gives a majorant
$$Y\left[X+
\frac{(1-c)^2(t-2\alpha)}{1+c+2\alpha(1-c)}R\right]
\le XY\max\left(1,\frac{1+t}{1+2\alpha}\right)$$
using $0\le R\le X/(1-c)$.
Since $\log(1/H(-v))$ is convex for $-1\le v\le1$,
$$XY\le Z^{(1+\theta)/2}=Z^{1/(1+t)}.$$
Also $1/Z=\prod_i (1-2b_i/(1+b_i))\ge1-2\alpha$.
Thus the first branch is at most 2. For the second it suffices
to show
$$\frac{a Z^{1/a}}{2-1/Z}\le2,\qquad
1\le a=1+t\le2,\quad 1\le Z\le2.$$
At fixed $a$ the logarithmic derivative in $Z$ has the sign of
$2Z-1-a$, so the maximum occurs at an endpoint. At $Z=1$ the
quantity is $a$, and at $Z=2$ it is $2a\,2^{1/a}/3$, increasing
in $a$ and at most $4\sqrt2/3<2$. This proves the claim.

Run python3 -B centroid_second.py for 8,640 exact rows and the
corresponding kernel checks, including $c=99/100$. No Lean
certification of this analytic argument is claimed. The endpoint
$c=1$ generally changes the pole order and is excluded.
