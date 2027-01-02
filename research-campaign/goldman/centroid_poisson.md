# A Poisson bound for single-column large valence

OpenAI Codex. Informal proof. This uses no total positivity or
alignment hypothesis on the multiplier.

Let $Q$ be analytic and zero-free on a neighborhood of the closed
unit disk, $Q(0)=1$, and assume $\Re(Q'(1)/Q(1))\ge0$.
Fix $0<\eta<1$. For all sufficiently large $p$, every at most
$p$-valent analytic primitive
$$ F'=PQ/(1-z)^{2p+1},\qquad\deg P\le p,\qquad F=\sum C_j z^j $$
whose first $p$ nonconstant coefficients are supported at one
index $1\le k\le(1-\eta)p$ satisfies **all** Goodman inequalities.
In fact the ratios to the Goodman right sides are bounded above
by $1-\epsilon$ for some $\epsilon(Q,\eta)>0$ when the input is
nonzero. Both thresholds are existential. The result includes
arbitrary fixed products of factors $1+i b z$, $-1<b<1$, with
no combined size restriction. The same holds for arbitrary fixed
powers of $(1-cz)^{-1}$ with $0<c<1$.

## The limiting transfer

Argue along a sequence $p\to\infty$. Vanishing input implies a
constant primitive by valence (otherwise its first nonconstant
order exceeds $p$). Write $m=p-k$, $D=\binom{2p}m$ and normalize
$W_k=(-1)^m D k C_k=1$. Pass to $k/p\to x\in[0,1-\eta]$.
Put $z_s=(s-1)/(s+1)$, $a=(1+x)/Q(z_x)$ and $S_p=P(1)$.
The column identity of [centroid_analytic.md](centroid_analytic.md)
gives
$$\frac{P(z)}{z^p}= S_p+
\frac{1-z}{D}[y^m]\frac{(1+y)^{2p}}{(z+y)Q(-y)}.$$
In particular $pS_p-P'(1)\to a/2$ by the binomial ratios
$\binom{2p}{m-j}/D\to(-z_x)^j$, bounded by one. By the same
centroid argument, $S_p$ is bounded. Pass to $S_p\to S$ with
$$ S=0\quad\text{or}\quad\Re(a/S)\ge1+2\Re(Q'(1)/Q(1))\ge1.$$
Define
$$ H(s)=Q(z_s)\left(S+\frac a{s-x}\right),\qquad
 f(s)=\frac{s^2-x^2}{2s(s+1)}H(s).$$
For $n>p$, $n/p\to t\in[1,\infty]$,
$$\frac{n C_n}{\binom{n+p-1}{2p}}\longrightarrow H(t).$$
Indeed in the transfer of centroid_analytic.md, $R\to Q(z_t)$
with $z_\infty=1$, $(p+k)/(n-k)\to(1+x)/(t-x)$, and
$$ E_k\to(1-z_t)\frac{Q(z_t)/Q(z_x)-1}{z_t-z_x}.$$
The last limit uses $r_j\to z_t^j$ and the binomial ratios above.
Dominated convergence follows from the absolutely summable
coefficients of $1/Q(-y)$ and the summable first absolute moment
of the coefficients of $Q$. Since $(1-z_t)/(z_t-z_x)=(1+x)/(t-x)$,
the terms sum to $H(t)$. Thus the limiting ratio to the Goodman
budget is $|f(t)|$. The task is to control this from valence.

## Continuing the strip limit down to the slit endpoint

Set $u=z/(1-z)^2=(s^2-1)/4$, where $s=(1+z)/(1-z)$, $\Re s>0$.
On any compact set in $\Re s\ge0$ with $|u|>1/4$ one has uniformly
$$ 2u^{1-p}dF/du=(1-1/s)Q(z_s)P(z_s)/z_s^p
\longrightarrow \Phi(s)=2\frac{s^2-1}{s^2-x^2}f(s).$$
Here we must go beyond the large-radius moment expansion of
[centroid_strip.md](centroid_strip.md).

To justify this, let $\rho=m/(2p-m)\to -z_x\in(0,1]$. In the
coefficient identity use a Cauchy circle of radius either $\rho$
or $\rho+1/p$, choosing one whose distance from $-z_s$ is at least
$1/(2p)$. Both circles remain in the common analyticity region
of $1/Q(-y)$. Stirling gives
$D\asymp p^{-1/2}(1+\rho)^{2p}\rho^{-m}$ uniformly. Changing
radius by $1/p$ costs a bounded factor in this estimate. With
$y=r e^{i\theta}$, the normalized absolute integration weight is
bounded by $C\sqrt p\,e^{-c p\theta^2}$ for $|\theta|\le\pi$,
by the squared modulus identity for $1+y$. The pole stays uniformly
away from the positive saddle, since $z_s=z_x$ would give
$|u|\le1/4$. Thus replacing $1/((z_s+y)Q(-y))$ by its limiting
value at $y=-z_x$ gives error tending uniformly to zero (the
$O(p)$ bound away from the saddle is absorbed by exponential decay).
The normalized integral of the binomial alone is one.

When the pole $-z_s$ lies inside this circle the crossed residue
also tends uniformly to zero. Up to a bounded factor its modulus is
$$ \frac{|1-z_s|^{2p}}{D|z_s|^m}
=\frac{|z_s|^k}{|u|^p D}
\le C\sqrt p\left(\frac{\rho}{(1+\rho)^2|u|}\right)^p $$
since $|z_s|\le\rho+1/p$ and $k+m=p$. The ratio is uniformly
below one. This proves the claimed limit, including boundary points.

## Phase forced by valence

The function $f$ is zero-free and analytic on the right half-plane.
Indeed its factorization is
$$ f(s)=\frac{Q(z_s)(s+x)}{2s(s+1)}(S(s-x)+a).$$
Any last-factor zero has real part at most $x-1<0$. Choose
a holomorphic logarithm $L=\log f$. It extends locally across
the imaginary axis except possibly zero. We claim
$$ \Im L(iT)-\Im L(-iT)\le0\qquad(T>0).$$

Fix $T$ and use $u=R e^\xi$, $R=(1+T^2)/4$, $s=\sqrt{1+4u}$
with the right-half-plane branch. Choose $h>0$ small so
$R e^{-2h}>1/4$. On $|\Re\xi|\le h$, $|\Im\xi|\le\pi$,
$$ V_p(\xi)=2p(F(z_s)-F(z_{s(-2h)}))/u^p\to\Phi(s) $$
uniformly, by the vertical then horizontal integration in
centroid_strip.md. Indeed the first part is $O(p e^{-p h})$
and the second integrates the preceding uniform limit against
$p e^{-p v}$ from $v=0$ to $2h+\Re\xi$. On the rectangle
a logarithm $M$ of the limiting function is
$L(s)+\log 2-\log(1+(1-x^2)/(4u))$, using the Taylor branch.
The last term agrees at the two endpoints. Logs $M_p$ of $V_p$
converge uniformly to $M$ by taking the logarithm of their ratio
to the limit near one.

If the claimed inequality fails, let $b$ lie strictly between
$\Im M(-i\pi)$ and $\Im M(i\pi)$. For $j=0,\ldots,p$ put
$\xi_j=i(-\pi+2\pi j/p)$. Solve
$$ p(\xi-\xi_j)+M_p(\xi)-ib=0.$$
Use disks of radius $c/p$ around
$\xi_j+(ib-M(\xi_j))/p$ with $0<c<1$ smaller than half the
endpoint margins. For large $p$ they lie in the open strip by
continuity near the endpoints and boundedness elsewhere. They
are disjoint since neighboring imaginary coordinates differ
by $(2\pi+o(1))/p$. Uniform convergence and continuity give
$|M_p(\xi)-M(\xi_j)|<c$ there. Rouché gives one solution per
disk, all mapping to the same value since
$u^p V_p(\xi)=(-R)^p e^{ib}$. This contradicts valence. The
argument uses **one continuous logarithm**, not principal phase
differences reduced modulo $2\pi$.

## Poisson monotonicity

The imaginary part of $L$ is bounded in the right half-plane
by the explicit factorization (the log of $Q$ is bounded on the
closed disk, and the linear factors have bounded arguments).
Its Poisson formula differentiated in the imaginary coordinate
and the Cauchy–Riemann equations yield, at real $t>0$,
$$ \frac d{dt}\log |f(t)|=
\frac{2t}{\pi}\int_0^\infty
\frac{y(\Im L(iy)-\Im L(-iy))}{(t^2+y^2)^2}\,dy\le0.$$
For $x>0$, $f(x)=1$ and $f$ has a simple pole at zero.
The derivative is strictly negative everywhere, since otherwise
the continuous boundary difference vanishes everywhere and
$|f(t)|$ is constant, impossible near zero. Thus $|f(t)|<1$
for $t\ge1$, including the limit at infinity. For $x=0$,
$f(0)=1/2$ by removal and monotonicity gives $|f(t)|\le1/2$.
A sequence with ratios tending to or exceeding one would now
contradict the subsequential bounds. This proves the theorem.

Exact Python controls in centroid_poisson.py check transfer,
residue and phase-normalization identities. The asymptotic,
Poisson and valence arguments are informal. No Lean claim.
