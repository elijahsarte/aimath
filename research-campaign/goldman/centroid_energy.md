# One input column and arbitrarily many fixed excess coefficients

OpenAI Codex. Informal proof building on [centroid_one.md](centroid_one.md),
[centroid_cone.md](centroid_cone.md) and [centroid_shift.md](centroid_shift.md).

For **each fixed** $d\ge1$ and all sufficiently large $p$, suppose
$$ F'(z)=A(z)/(1-z)^{2p+1},\quad \deg A\le p+d, $$
with analytic at most $p$-valent primitive in the disk. If among
$C_1,\ldots,C_p$ at most one is nonzero, **all Goodman rows hold**.
The input position may vary freely with $p$. The coefficients can
be complex. The threshold is existential. We give the boundary
energy argument separately because it does not require a degree
bound on the limiting polynomial.

## A rational modulus comparison

Suppose otherwise along a sequence, retaining $k,n,t_p=n/p,T_p$,
$\sigma,V_p,\mathcal R_p$ from centroid_one.md. Normalize the unique
input $W_k=1$. Indeed all zero inputs would give a constant by
valence. By concentration $k/p\to1$. As in centroid_shift.md the
rotation to positive input replaces $V$ by $V+\alpha P$ in the
real limit. Thus, by centroid_cone.md, with $q=z/(1+z)$,
$$ V_I/\sigma\to P,\quad V_R/\sigma^2\to-qP^2/2,\qquad
 P=(1+z)J,\quad f=qP=zJ\ne0,\quad a_{d+1}=O(\sigma^2). $$
Here $V_R,V_I$ denote coefficient parts of the rotated $V_p$.
The limits hold analytically on every fixed compact disk by the
geometric tail estimate, with derivatives. Write
$$ e=(p-k)/(p+k),\quad v=(1-z)^2/z,\qquad
 E_0=(1+e v/(1+e)^2)^{-1}. $$
This is the reciprocal derivative column in the normalization of
centroid_shift.md with $a_j$ replaced by $e^j$, by summing both
geometric series. Crucially,
$$ 1/B_k=q(T_p)/E_0(T_p),\qquad
 q/E_0=\frac{z+e(1-z)^2/(1+e)^2}{1+z}. $$
Here $B_k=2t_p(t_p+1)/(t_p^2-(k/p)^2)$.

Replace $V_R$ by $R$ as follows. If $p-k\le d$, leave it unchanged.
Otherwise in $G_k$ replace $a_j$ by $e^j$ only for $j\ge d+3$.
This gives a rational function with denominator $1+ez$ and bounded
numerator degree depending on $d$. Then
$$ R-V_R=o(\sigma^2/p) $$
on every fixed compact disk. Indeed successive ratios for $a_j$
differ from $e$ by $O((j+1)/p)$ and lie in $[0,e]$, using zero
after the last term. Thus $|a_j-e^j|\le O(j^2 e^{j-1}/p)$.
When $p-k\ge d+1$, $e^{d+1}=O_d(a_{d+1})$, so the error starts
at $O_d(e^{d+2}/p)=o(\sigma^2/p)$. The imaginary part $V_I$ is
a polynomial since the comparison input is real.

Define
$$ W=R+\frac{q}{2E_0}(R^2+V_I^2),\qquad
 D_p=(1+z)(1+ez)^2 W,\quad L=\max(\sigma^2/p,\|D_p\|). $$
The norm is the largest absolute coefficient of this bounded-degree
polynomial. Hence $L=o(\sigma^2)$ by the tangent limits. Extract
$$ \sigma^2/(pL)\to N,\qquad W/L\to W_0=D/(1+z) $$
with $N$ and $D$ not both zero. Moreover $D(-1)\le0$, since the
numerator of $q/E_0$ is negative at $-1$ for $e<1$ and the squares
there are nonnegative.

## Output inequality

Actual failure is $|B_k+\mathcal R_p V_p|>B_k$. After squaring
and dividing by $2B_k$, we obtain
$$ 0\le W_0(T)+N(1-T)^2(1+T)f'(T)^2/4,\qquad T=\lim T_p. \tag{1} $$
Indeed the first correction to $\mathcal R_p$ at $z=T_p$ is
$$ -\frac{(1-z)^2}{4p}\mathcal A,\qquad
 \mathcal A g=2g'+zg''. $$
This follows by expanding each fixed
$r_j=\prod_{h=1}^j(n-p-h)/(n+p-h)$, valid for large $p$ including
the zero case. It applies also to the normalized real parts here.
For example, $p|r_j-T_p^j|=O(j^2)$ uniformly by telescoping the
ratios until the first zero, and analytic bounds on a larger disk
give summable domination. Since $B_k^{-1}$ is bounded, the squared
real part has correction $O(\sigma^4/p)$. The remaining correction
after division by $L$ is $N(1-T)^2/4$ times
$$ \mathcal A(qP^2/2)-qP\mathcal A P
   =\frac{(P/(1+z)+zP')^2}{1+z}=(1+z)f'(z)^2 $$
at $T$, proving (1).

## Boundary comparison

Use $E,Y,X=Y-E$ on the fixed strips of centroid_shift.md. Here $E$
has real coefficients and
$$ E=E_0+o(1/p). $$
Indeed the reciprocal derivative column differs from its geometric
version by $O(e/p)$ there, using the ratio estimate above and for
$j=1$ the sharper $|a_1-e|\le e/p$. The strip primitive averaging
changes the geometric column by $O(e/p)+O(e^{-cp})$ since its
derivatives are $O(e)$. All estimates hold also on smaller complex
neighborhoods. With $\partial=(z/s)d/dz$,
$$ X_R=qR+(\sigma^2/2p)\partial(f^2)+o(\sigma^2/p),\qquad
 X_I=qV_I-(\sigma/p)\partial f+o(\sigma/p). $$
Write $J_p=\log Y-\log E$. In coefficient parts,
$$ (e^{2(J_p)_R}-1)E/2=X_R+(X_R^2+X_I^2)/(2E)
                            =qW+o(\sigma^2/p). $$
The two derivative terms cancel by the product rule. Consequently
$(J_p)_R/L\to qW_0$ and $(J_p)_I/\sigma\to f$.

At $s=iy$ with $y>0$, $z=(s-1)/(s+1)$, the endpoint argument of
centroid_shift.md gives
$$ \Im(qW_0)+N\Im f\,\Im(zf')/y\le0. \tag{2} $$
Indeed the upper inverse displacement has real part
$\sigma\Im f/p+o(\sigma/p)$ and its imaginary part multiplied by
$p$ is $-\Im(J_p)_R-(\sigma^2/p)\Im f\,\Re(\partial f)+o(L)$.
The lower expression has opposite sign. Periodicity and reality
of $E$ eliminate its imaginary derivative at the endpoint, and
the quadratic remainder $O(\sigma^2/p^2)$ is $o(L)$. Strict positivity
in (2) would give $p+1$ distinct inverse images as before.

## Positive boundary energy

Let $K(s)=W_0(z_s)/(s+1)$ and $c=\lim_{s\to0}sK(s)=D(-1)/2\le0$.
The rational function $K-c/s$ is bounded analytic on the closed
right half-plane and vanishes at infinity. By (2),
$$ \Re K(iy)\le -2N\Im f(z)\Im(zf'(z))/(1+y^2). $$
Poisson integration at $t=\lim t_p$ and the substitution
$y=\cot(\theta/2)$ on the upper ray therefore give
$$ W_0(T)\le(1+1/t)c-N H(T),\quad
 H(T)=\frac2\pi\int_0^\pi
 \frac{(1+T)(1-\cos\theta)}{|1-Te^{i\theta}|^2}
 \Im f(z)\Im(z f'(z))\,d\theta,\quad z=e^{i\theta}. $$
This covers $t=\infty$ by continuity, since the weight is bounded
for $T$ near one. A strict boundary gap on any interval gives a
strict inequality even there, by the positive limiting Poisson
kernel after multiplication by $1+t$.

For $0\le T<1$ make the disk automorphism
$z=(T+w)/(1+Tw)$ and put $g(w)=f(z)=\sum b_jw^j$. The weight
becomes $(1-\cos\varphi)/(1+T)$ for $w=e^{i\varphi}$, and
$zf'(z)d\theta=wg'(w)d\varphi$. Sine orthogonality gives
$$ (1+T)H(T)=\sum_{j\ge1}j b_j^2-
     \frac12\sum_{j\ge1}(2j+1)b_j b_{j+1}
 = b_1^2/4+\sum_{j\ge1}(2j+1)(b_j-b_{j+1})^2/4. $$
All sums converge absolutely. As $b_1=(1-T^2)f'(T)$ and $g$ is
nonconstant, this gives the strict bound
$$ H(T)>(1-T)^2(1+T)f'(T)^2/4. $$
At $T=1$ the weight is one and $H(1)=\sum j[z^j]f\, [z^j]f>0$,
so the strict bound persists. Together with (1) this forces $N=c=0$.
Equality in Poisson comparison then gives zero real part everywhere,
hence $K=0$ by decay. This contradicts the normalization of $D,N$.

Run python3 -B centroid_energy.py for finite rational checks of the
energy identity, geometric transfer, and differential correction.
The analytic proof remains informal. No Lean certification.
