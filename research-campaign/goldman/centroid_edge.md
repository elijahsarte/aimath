# Removing the lower band edge in the large-valence theorem

OpenAI Codex. Informal proof, using the phase count in
[centroid_clusters.md](centroid_clusters.md) and the reflected
normalization in [centroid_band.md](centroid_band.md).

**Theorem.** In centroid_band.md one may take $a=0$. Thus for any
fixed $0<b<1$ and fixed $Q$ analytic and zero-free on a neighborhood
of the closed disk with $Q(0)=1$, $\Re(Q'(1)/Q(1))\ge0$, there
exist $p_0,\epsilon>0$ such that for $p\ge p_0$, all Goodman rows
hold for every at most $p$-valent primitive with
$$ F'=PQ/(1-z)^{2p+1},\qquad\deg P\le p,\qquad
\sum_{k>bp}^{p}|W_k|\le\epsilon\sum_{k=1}^p |W_k|,$$
where $W_k=(-1)^{p-k}\binom{2p}{p-k} k C_k$. There is uniform
strict ratio slack if $W_k=0$ for all $k>bp$. The constants are
existential. Neither factorization of $Q$ nor input sparsity is
required. This proof concerns the displayed derivative class only.

## Setup and reflected product

Assume a sequence of failures with $p\to\infty$ and leakage tending
to zero, normalized as before. Retain $z_s=(s-1)/(s+1)$,
$\mu,\nu,S,B,H,\Phi$ from centroid_band.md, now on $[0,b]$.
In particular $|\mu|\le\nu$, $\nu([0,b])=1$ and
$$ B(s)=S+\int\frac{(1+x)\,d\mu(x)}{Q(z_x)(s-x)},\quad
 H(s)=Q(z_s)B(s),\quad \Phi(s)=(1-1/s)H(s).$$
The centroid, limiting failure and strip inequalities apply
unchanged. In order, these are
$$ S\ne0\implies\Re([s^{-1}]B/S)\ge1,\qquad
|H(t)|\ge\int B_t(x)\,d\nu(x),\qquad
\Delta_{\mathcal A_T}\arg\Phi+2\pi e\le0. $$
Here $1\le t\le\infty$, $B_t(x)=2t(t+1)/(t^2-x^2)$ with limiting
value two, and $e$ counts exterior zeros. For each fixed $T>0$
the arc and exterior stay away from the entire interval $[0,b]$.

The zero order $h$ at infinity and leading coefficient
$C=[s^{-h}]B$ are finite and $C\ne0$. The nonzero zeros $y$ of
$B$ in the closed left half-plane may now accumulate at zero.
With multiplicities define
$$ J(v)=\prod_y(1-y^2/v),\qquad
 f(s)=\frac{(-1)^h C^2 Q(z_s)s^{1-2h}J(s^2)}
 {2(s+1)B(-s)}. \tag{5}$$
The bounds below justify convergence. After cancellation, $f$ is
holomorphic and zero-free in the open right half-plane.

## Control of zeros and arguments

The following estimates apply equally to $B$ and its atomic
approximants described below. Write $\gamma=3/4$. They are uniform
for approximants since their measures have bounded mass in total
variation, their leading term at infinity is fixed and they converge
locally uniformly off $[0,b]$.
We have
$$ \sum_y |y|^\gamma<\infty,\quad
 \left|\Delta_{-it\to it}\arg B(-s)\right|=O(t^{-\gamma})
 \quad (t\downarrow0) $$
on the semicircle through $t$, avoiding zeros on the path.
To see this consider $G(w)=w^2 B(-w^{1/\gamma})$ using the power
on $\Re w>0$. It is bounded on every bounded half-disk since the
image before the minus sign has argument at most $2\pi/3$ in
absolute value and $B$ there after negation is $O(1+|w|^{-1/\gamma})$.
In a fixed disk $|w-d|<d$, $d>0$ chosen with $G(d)\ne0$, Jensen's
formula bounds the sum of distances of its zeros to the circle.
For small $w$ in any fixed closed subsector of the right half-plane
this distance is comparable to $|w|$. Applying this to
$w=(-y)^\gamma$ proves the zero sum near zero. Away from zero
ordinary compact convergence and the prescribed order at infinity
give uniform bounds.

For detail on variation, write $r=t^\gamma$. The scaled semicircle
$w=r e^{i\theta}$, $|\theta|\le\gamma\pi/2$, lies in
$|w-d|<d$ at distance comparable to $r$ from its boundary.
It fits in a disk centered at $Ar$ of radius $cr$ where
$A>c>0$ are fixed: choose $A>1/(2\cos(\gamma\pi/2))$ and then $c$
strictly between the maximal scaled distance and $A$. Use nested
larger radii $c<c_1<c_2<A$. In the fixed tangent disk factor $G$
by its Blaschke product of zeros, leaving a bounded zero-free
function. After scaling to bound one, minus the log modulus of
this last factor is positive harmonic, hence $O(1/r)$ on the
largest scaled disk by Harnack from $d$. Its harmonic conjugate
varies by $O(1/r)$ on the smaller disks by interior derivative
estimates. There are $O(1/r)$ zeros in the disk of radius $c_1r$,
and each Blaschke factor there has bounded argument variation on
the circular arc between the specified endpoints (a linear factor
on a circular arc turns by at most $2\pi$ in net argument).
For the remaining zeros the negative log modulus of their product
is positive harmonic on the disk of radius $c_1r$. At $Ar$ it is
$O(1/r)$: the pseudohyperbolic distances there are bounded below
by a positive constant by separation, and one minus their squares
is at most a constant times the corresponding zero's distance to
the boundary of the fixed disk divided by $r$, by the disk formula.
Apply Jensen's sum again, then Harnack and the interior derivative
estimate on the smaller disk. This proves the variation bound,
also after removing $w^2$.

The same estimates give
$$ |(\log f)'(s)|=O(t^{-1-\gamma})\quad\text{for }|s-t|<c_0 t $$
for a fixed sufficiently small $c_0>0$. Indeed the harmonic factors
just considered have log derivative $O(1/r^2)$ in the $w$ plane
on the smaller disk and $|dw/ds|=O(r/t)$. Zeros within a small
fixed fraction of $t$ of the positive real point $s=t$ cancel
against $J(s^2)$: divide the corresponding Blaschke factors by
$s+y$ for zeros $y$ of $B$ near $-t$. Each remaining log derivative
is $O(1/t)$ by scaling, since the map $s\mapsto s^\gamma$ is
conformal near the scaled point 1 and the reflected Blaschke
denominators stay separated. There are $O(t^{-\gamma})$ such zeros.
Other local factors have the same bound by separation. For the
remaining factors of $J$, those with $|y|\ge t/2$ contribute
$O(t^{-1-\gamma})$ by counting and separation, those smaller by
summing $O(|y|^2/t^3)$. These arguments also bound the semicircle
variation of $\arg J(s^2)$ by $O(t^{-\gamma})$ by splitting the
same sum, with at most a bounded turn per large factor.

## Passing the phase inequality

Take atomic measures as in centroid_band.md, matching the coefficients
through order $h$ at infinity and all nonzero imaginary-axis zeros
of modulus at least $1/j$ with multiplicities at stage $j$.
All matched functions are continuous on $[0,b]$. Nodes at zero
are allowed. The reflected products converge locally uniformly
away from zero by the uniform zero sum, convergence of zeros on
compact sets and the exact boundary matches. Formula (5) for
finite measures follows by canceling left and right factors as
in centroid_band.md. A possible left numerator zero at zero
contributes the factor one to $J$. If zero is a pole, its linear
denominator factor is retained exactly as for all other nodes.
No positivity of the finite residual exponent $h+l-1$ is needed.

Thus the same winding identity on arcs away from zeros gives
$$ \Im\log f(iT)-\Im\log f(-iT)\le0 $$
almost everywhere. To justify Poisson without boundedness at zero,
apply the differentiated formula first to the finite approximants.
Their log imaginary parts are individually bounded by factorization.
For each $T$ outside a null set the differences converge by (5)
and the variation of a continuous logarithm on the semicircle or
any deformed arc. The bounds above give a uniform $O(T^{-\gamma})$
majorant near zero. On compact annuli the variations are bounded
by local uniform convergence after factoring finitely many zeros,
and near infinity the fixed leading term gives a uniform bound.
Dominated convergence therefore gives Poisson monotonicity of
$|f(t)|$ on the positive ray, strictly decreasing unless constant.
In particular $1/f$ is bounded along $0<t\le1$.

## A possible point mass at zero

Set $v=s^2$ and
$$ M(v)=\frac{H(s)}{2s(s+1)f(s)}
 =\frac{(-1)^h B(s)B(-s)s^{2h-2}}{C^2 J(s^2)}.$$
This is single-valued off $[0,b^2]$ with removal at all other
zeros of the denominator by construction. It has leading term
$1/v$ at infinity. Write
$$ E(v)=M(v)-\int_{x>0}\frac{d\mu(x)}{f(x)(v-x^2)}.$$
It extends holomorphically across every positive $v$. Indeed the
integrand after combining terms is
$$ \frac1{s-x}\left(
 \frac{(1+x)Q(z_s)}{2s(s+1)Q(z_x)f(s)}-
 \frac1{(s+x)f(x)}\right),\quad x>0, \tag{6}$$
with a removable diagonal, and there is also
$Q(z_s)(S+\mu(\{0\})/(s Q(-1)))/(2s(s+1)f(s))$.
Consequently $E$ is analytic on the punctured plane.

We show that $E$ has only a possible simple pole at zero. On positive
$s=t$ the derivative bound and boundedness of $1/f$ give (6) the
uniform estimate $O(t^{-2-\gamma})$ for $t/2<x<2t$ by the mean
value bound along the real interval. Elsewhere it is $O(t^{-2})$.
Thus $E(v)=O(v^{-1-\gamma/2})$ on the positive ray near zero.

On a sequence of full circles $|v|=t^2\to0$ we have
$|E(v)|\le\exp(O(t^{-\gamma}\log(1/t)))$.
Indeed in each small dyadic annulus choose $t$ avoiding the
moduli of all zeros $y$ by at least $t^2$, possible by the zero
sum. Each factor of $J$ with $|y|\ge t/2$ then has modulus at
least a constant times $t^2$, and the smaller ones have summed
absolute log $O(t^{-\gamma})$. Away from $|s-t|<c_0t/2$ use
the formula for $M$ and the Cauchy transform directly with
$\Re s\ge0$, so both $s,-s$ stay at distance $\gg t$ from the
positive interval. Inside that neighborhood integrate the log
derivative bound from $t$ and use (6), removing the diagonal as
above for $x$ close enough to $t$ and using separation otherwise.

On the slit plane $0<\arg v<2\pi$ multiply $v^2 E(v)$ by
$\exp(-\delta(-v)^{-\sigma})$ with
$\gamma/2<\sigma<1/2$ and principal power. It is bounded at
the two edges by the positive-ray estimate and tends uniformly
to zero on the chosen small circles. The maximum principle with
a fixed outer circle, followed by $\delta\downarrow0$, bounds
$v^2 E(v)$ near zero. Its removable value must vanish by the
positive-ray estimate. Thus $E(v)=c/v$ by its behavior at infinity.

To evaluate $c$, average $t^2 E(t^2)$ over $[d,2d]$ with normalized
Lebesgue measure for dyadic $d\downarrow0$. Contributions from
$x>0$ outside $[d/2,4d]$ tend to zero by dominated convergence.
Inside this interval the scaled expression (6) is bounded by
$$ C_1\min(d^{-\gamma},d/|t-x|),$$
so its averaged integral is
$O((1+|\log d|)|\mu|([d/2,4d]))$. This tends to zero along a
subsequence by summability of those masses over the dyadic scales
and divergence of the harmonic series. Thus
$|c|\le |\mu|(\{0\})/(2\lim_{t\downarrow0}|f(t)|)$, allowing
an infinite denominator. In particular
$$ d\lambda=\mathbf1_{x>0}d\mu/f(x)+c\delta_0,\quad
 M(v)=\int\frac{d\lambda(x)}{v-x^2},\qquad\int d\lambda=1.$$

## Strictness

As in centroid_band.md, the limiting failure inequality now
requires constant modulus of $f$ on the positive ray, no mass
of $\nu$ at zero (the factor there is at most one half), and
$\lambda$ a probability measure. Constant modulus at infinity
gives $h=0$. By (5), along positive $s\downarrow0$,
$|J(s^2)|=o(s^{-2})$ since $s B(-s)\to0$ by dominated convergence.
But $J(1/z)$ is entire of growth $\exp(O(|z|^{\gamma/2}))$ by
the zero sum and $\log(1+u)\le C_2 u^{\gamma/2}$. Applying the
same slit argument to $v J(v)$ at zero shows it is removable with
value zero. Thus $J=1$ and $B$ has no nonzero left zeros.

We have $B(s)B(-s)=S^2 s^2 M(s^2)$. Form $U$ by the positive
spectral approximation in centroid_band.md, choosing positive nodes
in $(0,b]$ throughout. Then $U(s)=\int s/(s-x)\,d\tau(x)$ for a
probability on $[0,b]$, and $U(s)U(-s)=s^2 M(s^2)$.
The quotient $B/(S U)$ extends by reciprocal reflection off zero,
as both functions have no zeros on the closed left half-plane
apart from the possible singular point zero. On that half-plane
near zero $|U(s)|\le1$ and $|U(s)|\gg |s|$, since the summands
have arguments in a common quadrant and moduli at least
$|s|/(|s|+b)$. Also $|B(s)|=O(1/|s|)$ and $|B(s)|\gg |s|^3$.
For the lower bound multiply (5) by its conjugate reflected across
the real axis. The product $f(s)\overline{f(\bar s)}$ is constant
in the right half-plane by the identity theorem. Thus
$|B(-s)\overline{B(-\bar s)}|\gg |s|^2$ there, implying the bound.
Consequently the quotient has at most polynomial growth on both
halves near zero, hence is meromorphic there. The reciprocal
reflection identity forces order zero. The quotient equals one
on the sphere, and $[s^{-1}]B/S$ is the mean of $\tau$, at most
$b<1$, contradicting the centroid. This proves the theorem.

The analytic proof is informal. centroid_edge.py checks finite
algebraic controls for the reflected product and the possible
point mass at zero. No uniform constants are extracted.
