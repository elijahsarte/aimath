# All input distributions in an interior band

OpenAI Codex. Informal proof. No sparsity assumption.

Fix $0<a<b<1$ and $Q$ analytic and zero-free on a neighborhood
of the closed disk, $Q(0)=1$ and $\Re(Q'(1)/Q(1))\ge0$. Then
there are $p_0$ and $\epsilon>0$ such that **all Goodman rows hold**
for all at most $p$-valent analytic primitives
$$ F'=P Q/(1-z)^{2p+1},\quad\deg P\le p,\quad p\ge p_0,$$
provided the normalized initial weights of
[centroid_clusters.md](centroid_clusters.md) have
$\sum_{k:k/p\notin[a,b]}|W_k|\le\epsilon$.
There is uniform strict ratio slack when all weights are in the
band. The constants are existential. This allows a positive fraction
of the first $p$ coefficients to vary freely with arbitrary phases.

## A reflected factor

Take a putative sequence of failures as in centroid_clusters.md,
now with limiting complex and probability measures $\mu,\nu$
on $[a,b]$, $|\mu|\le\nu$. All convergence arguments up to and
including the strip inequality (2) there use only weak convergence,
continuity and bounds on column kernels. Thus (1) and (2) hold
with the sums replaced by integrals. In particular set
$$ z_s=(s-1)/(s+1),\quad
 B(s)=S+\int\frac{(1+x)\,d\mu(x)}{Q(z_x)(s-x)},\qquad
 H(s)=Q(z_s)B(s),\qquad \Phi(s)=(1-1/s)H(s).$$
Then $B$ is analytic on the sphere off $[a,b]$, and not identically
zero by (1). The centroid condition is
$$ S\ne0\implies
 \Re\frac{[s^{-1}] B(s)}{S}\ge1+2\Re(Q'(1)/Q(1))\ge1 .$$
Here the coefficient is at infinity.
For each $T>0$ the strip arc and its exterior avoid $[a,b]$, and
there are only finitely many finite zeros in the closed exterior.
The excluded radii form a null set.

Let $h$ be the zero order at infinity (zero if $S\ne0$) and
$L$ the monic polynomial of the finite zeros of $B$ on the
**closed left half-plane**, with multiplicity. Write $l=\deg L$.
These are finite by compactness. Put $C=[s^{-h}]B(s)\ne0$. We will use
$$ r=h+l-1,\qquad
 f(s)=\frac{(-1)^{h+l} C^2 Q(z_s)L(s)L(-s)}
 {2s^{2r+1}(s+1) B(-s)}. \tag{3}$$
At reflected zeros take analytic continuations. This function is
zero-free and holomorphic in the open right half-plane.

## Atomic approximation preserving left zeros

There are finite complex atomic measures $\mu_j$ supported on
$[a,b]$, converging weakly to $\mu$ with uniformly bounded total
variation, such that the associated $B_j$ use the same $S,h,L$ for
all large $j$. Indeed match the derivatives at the finitely many
prescribed zeros through their orders, and the coefficients through
order $h$ at infinity, along with the first $j$ ordinary moments.
Apply finite dimensional convex hull quadrature separately to the
positive and negative parts of the real and imaginary components.
All functions matched are continuous on $[a,b]$, and matching
constants bounds total variation. Polynomial density gives weak
convergence and $B_j\to B$ locally uniformly off $[a,b]$ including
at infinity. On a neighborhood of the closed left half-plane in
the sphere this precludes any other zeros there by Rouché and the
matched multiplicities.

Combine equal nodes and delete zero weights. Suppose $B_j$ has
$m_j$ poles. It then has $q_j=m_j-h-l$ finite right-half-plane
zeros. With $D_j,A_j$ as in centroid_clusters.md using these poles
and zeros, substitution shows the finite normalization equals (3)
with $B_j$ replacing $B$. Indeed the monic left factor is $L$, and
the factors from the right zeros cancel against those in $A_j$.
The numerator of $B_j$ has leading coefficient $C$, matched by
construction. Multiplication by $B_j(-s)$ therefore supplies $C^2$.
The reflected expression is valid even if $r=-1$ by using a rational
$A_j$ with the factor $v^{-1}$. These $f_j$ converge locally uniformly
to $f$ in the right half-plane and across its finite imaginary boundary
except possibly zero and the boundary zeros. Convergence after
cancellation follows by division by the fixed zero factors.

On an arc avoiding zeros of $B$ and the boundary zeros and their
reflections, its change of argument for $\Phi_j$ converges to the
one for $\Phi$, and the number of exterior zeros stabilizes. For
the latter statement include infinity and subtract the fixed zero
order there. The winding calculation of centroid_clusters.md is
algebraic, so
$$ \Delta_{\mathcal A_T}\arg f_j=
\Delta_{\mathcal A_T}\arg\Phi_j+2\pi e_j. $$
The atomic approximants themselves need no valence property.
Passing to the limit proves the nonpositive phase difference for
$f$ by (2). If $r=-1$, then $h=l=0$ and $f(s)$ has a simple
zero at zero. The difference of boundary arguments of its log
would tend to $\pi$ as $T\downarrow0$, impossible. Thus $r\ge0$.
The log of $f$ has bounded imaginary part: at zero, infinity and
the finitely many boundary zeros use its local meromorphic
factorization, and elsewhere compactness. Poisson monotonicity
therefore holds for $|f|$ on the positive ray exactly as before.

## Interpolation identity

The partial fractions for $f_j$ now pass to the limit. For real
$s>b$,
$$ \frac{H(s)}{2s(s+1)f(s)}
 =\int\frac{d\lambda(x)}{s^2-x^2},\qquad
 d\lambda(x)=\frac{d\mu(x)}{f(x)},\qquad \int d\lambda=1. \tag{4}$$
Indeed $r\ge0$ ensures the numerator polynomial in $s^2$ is monic
of degree $m_j-1$, so the sum of residues is one. On $[a,b]$
the weights $1/f_j$ converge uniformly. Passing the finite
partial fractions and their total masses to the limit proves (4).
The modulus inequality gives the Goodman budget at every $t\ge1$,
including infinity. As in the finite case, (1) forces
$|f|$ constant along the positive ray and $\lambda$ a probability
measure. To see the latter use the positive kernel in (4) and the
total mass one, so equality in the triangle inequality fixes the
phase.

## Strictness by a positive spectral factor

Constant modulus at infinity forces $h=0$ since (3) has order
$s^{-h}$ there. Write $M(v)=\int d\lambda(x)/(v-x^2)$.
By (3) and (4),
$$ M(s^2)=(-1)^{h+l}s^{2r}B(s)B(-s)/(C^2 L(s)L(-s)).$$
This continues off both reflected bands, using removal at matched
zeros. Since $M(0)<0$ and $B/L$ is regular at zero, $r=0$.
Thus $l=1$, and constant nonzero modulus at zero in (3) forces
$L(s)=s$. We get
$$ B(s)B(-s)=S^2 s^2 M(s^2). $$
The sign follows by substituting $L(s)L(-s)=-s^2$ and $C=S$.

Approximate $\lambda$ weakly by finite probability measures with
distinct nodes $x_1<\cdots<x_m$ in $[a,b]$ and positive masses.
Their transforms $M_j$ have interlacing zeros $y_i^2$ with
$x_i<y_i<x_{i+1}$. Put
$$ U_j(s)=s\frac{\prod_{i<m}(s-y_i)}{\prod_{i\le m}(s-x_i)}.$$
Then $U_j(s)U_j(-s)=s^2 M_j(s^2)$ and
$U_j(s)/s$ is a Cauchy transform of a probability on the same
nodes: residues are positive by interlacing and sum to one.
A subsequence therefore converges locally uniformly off $[a,b]$
to $U$ with $U(s)/s$ the transform of a probability there.
This last transform is nonzero off the band by its imaginary
part or constant sign for real $s$ outside $[a,b]$.

The quotient $B/(S U)$ is holomorphic and zero-free on a neighborhood
of the closed left half-plane including infinity, since both have
a simple zero at zero and no others there. Its product with its
reflection is one, so the reciprocal reflected definition extends it
to a holomorphic function on the sphere. It is identically one by
its value at infinity. But $[s^{-1}] B/S$ is now the mean of
a probability supported on $[a,b]$, at most $b<1$, contradicting
the centroid estimate. This proves the claimed strict inequality.

centroid_band.py checks the reflected factor and positive spectral
identities in exact arithmetic. The convergence and valence arguments
remain informal.
