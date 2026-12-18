# Further poles on the outward radius

OpenAI Codex. Informal extension of [centroid_residues.md](centroid_residues.md).
Fix integers $h\ge1$, $d\ge0$ and $0<c_*<1$. For all sufficiently
large $p$ depending only on these three parameters, all Goodman
rows hold for every analytic at most $p$-valent primitive with
$$ F'(z)=\frac{A(z)}{(1-z)^{2p+1}D(z)},\quad
 \deg A\le p+d,\quad D(z)=\prod_{i=1}^h(1-c_i z),\quad 0\le c_i\le c_*. $$
The coefficients of $A$ are arbitrary complex. The additional poles
can repeat, move and escape to infinity. Equality for a nonconstant
primitive requires the reciprocal mixtures in centroid_stability.md
with $k\ge p-d+\deg D$, and each such mixture gives equality.
If $d<\deg D$ all rows are strict.

We can assume $d\ge h$ throughout the proof by enlarging $d$ and
imposing the actual numerator degree again for the equality case.
We describe the changes to the earlier proofs, in particular why
the rational denominators preserve each sign.

## Concentration

In [centroid_excess.md](centroid_excess.md) replace $A_p$ by $A/D$.
The column decomposition now has $U=N/D$ with $\deg N\le d$ since
the other Laurent polynomials have no positive powers. The output
functional $\mathcal R_p$ acts by the same coefficient ratios on
$U$, an absolutely convergent series on a uniformly larger disk.
Take limits of the $c_i$ along a subsequence. The boundedness
argument for $N$ is unchanged. If unbounded, divide by its coefficient
norm and use the strip limit with a nonzero rational $U$. Its
extra poles are strictly in the left half-plane in $s$, so contribute
zero limiting turn on the shrinking-endpoint arc. Thus $N$ is
bounded. The strip arcs and their small neighborhoods used in the
saddle estimates can be kept inside the disk of convergence in $z$.

For the limiting function
$$ B(s)=U(z_s)+\int(1+x)/(s-x)\,d\mu(x) $$
in centroid_excess.md, the entire pole divisor outside $[0,1]$
is now $P_0(s)=\prod_{j=1}^e(s+\lambda_j)$ with $\lambda_j\ge1$,
counting only actual poles. In the two reflected formulas there
replace $(1-1/s^2)^e$ by $\prod_j(1-\lambda_j^2/s^2)$.
All reflected poles of $B(-s)$ still cancel, and multiplying the
partial fraction expansion by $P_0(s)$ gives the same atomic zero
count and the same expression for $M(v)$ as before. In the proof
at zero the disk for Jensen can be chosen to exclude all the fixed
poles. The reflected factors have growth $O(|s|^{-2e})$ there
and their logarithmic derivatives are $O(1/|s|)$. At the diagonal
the extra rational term is analytic on a neighborhood of $[0,1]$.
These changes leave the phase, interpolation and spectral steps of
centroid_excess.md intact. In particular after equality one gets
the same effective function
$$ V_0(s)=s^{e-l}\prod_y(s-y)/P_0(s) $$
where $y$ runs over the $l\le e$ nonzero left zeros. The square
of its modulus normalized at $s=1$ on the real diameter in $z$
is the square of a Stieltjes mixture of $(1+cz)^{-1}$,
$0\le c\le1$.

In $z$, every possible finite pole of $V_0$ lies on the **positive**
real axis beyond one. Such a genuine pole is also a pole of
$V_0 V_0^\#$ there, whereas the Stieltjes mixture is analytic
along that ray. Equality by analytic continuation rules them all
out. Thus $V_0$ is polynomial in $z$ and hence constant by the
coefficient argument in centroid_excess.md. As there, this gives
concentration at $x=1$, alignment and $U\to2$ after output
rotation. This pole argument uses reality of the pole locations.

## Modified tangent scale

Use $D(z)=\sum_{i=0}^h(-z)^i d_i$ with $d_i\ge0$, $d_0=1$.
For each input column write
$$ DG_k=2D+(1-z)\sum_{j\ge1}(-z)^{j-1}b_j,\qquad
 b_j=\sum_{i=0}^h d_i a_{j-i}, $$
with $a_l=0$ for $l\le0$ in this convolution. Use the output
rotation and replace $a_{d+1}$ in [centroid_one.md](centroid_one.md)
by $b_{d+1}$. Use the polynomial obtained by truncating $DG_k$
in this formula at $j=d$ when forming the numerator of $V_p$,
so that
$$ V_p=\frac{D_p-(-z)^d(1-z)\sum W_k b_{d+1}R_k(z)}D,\quad
 R_k=\sum_{l\ge0}(-z)^l b_{d+1+l}/b_{d+1}. $$
Zero denominators in $R_k$ mean the whole tail is absent.
The tangent scale is
$$ \rho=\max\{\sum(\nu_k-\Re W_k),\sum\nu_k b_{d+1},
                 \|\Re D_p\|,\|\Im D_p\|^2\}. $$
It tends to zero. The tail kernels are convex combinations of
the shifted kernels in centroid_one.md with shift indices between
$d+1-h$ and $d+1$, so all their convergence statements persist.
In particular near $x=1$ use the geometric bound, and at $t=\infty$
in the output apply the alternating-difference estimate after
each fixed shift by a monomial of $1/D$, then sum by domination.
All coefficients of $1/D$ are bounded by a uniformly summable
sequence since $c_i\le c_*<1$.

Suppose $\rho>0$ and the deficit is at most $o(\rho/p)$ along a
sequence, as in centroid_stability.md. Put $\sigma=\sqrt\rho$.
With the measures $\gamma,\eta$ of centroid_one.md using the new
tail, and $D_\infty=\lim D$, the limiting real and imaginary
coefficient parts on their respective scales are
$$ V=\frac{D_R-(-z)^d(1-z)\int(1+\theta_x z)^{-1}d\beta(x)}{D_\infty},
 \quad P=D_I/D_\infty,\quad
 \beta=\gamma-\theta_x^{d+1}D_\infty(-1/\theta_x)\eta, $$
where $D_R,D_I$ are polynomial limits. The multiplier of $\eta$
is interpreted continuously at $\theta_x=0$. Indeed the convergence
of each fixed $a_j$ to $\theta_x^j$ is uniform.
At $s=0$ the singular coefficient in the boundary comparison is
now $-\beta(\{0\})/D_\infty(-1)-P(-1)^2/4$, which is at most
$\eta(\{0\})-P(-1)^2/4$. The same maximum principle gives
$\beta=\gamma\ge0$, $P(-1)=0$ and
$$ V+\alpha P+qP^2/2=0. $$
Multiply by $D_\infty^2$. All terms outside the integral are
polynomial since $P(-1)=0$. Every arbitrarily high coefficient
of $(1-z)D_\infty\int(1+\theta_x z)^{-1}d\gamma$ has a single
sign, strictly nonzero if $\gamma$ charges $\theta_x>0$.
Hence $\gamma$ is supported at $x=1$. If $P=0$, then $\alpha=0$
as before, and multiplying the identity by just $D_\infty$ forces
$\gamma=0$ by degree $d+1$, followed by $D_R=0$, a contradiction
to normalization. Thus $f=qP$ is nonconstant and analytic on a
neighborhood of the closed disk. This is enough for the energy
identity of centroid_energy.md, including its $T=1$ conclusion.

## Residues, gap and equality

After recentering we now have exactly (1) and (2) of
centroid_residues.md, since $b_{d+1}\ge a_{d+1}$.
Consequently (3)–(8) and the strict energy argument there apply
with the following changes.

* The added $U$ in the transfer lies in a fixed larger disk of
  analyticity, so in (5) choose the disk for the derivative estimate
  inside that disk. The correction $R-V$ does not involve $U$.
* In $K_p$ the additional possible poles away from $[-1,1]$ are
  at $-\lambda_i=-(1+c_i)/(1-c_i)$, with multiplicities at most
  twice those from $D$. The sign computation on $(-1,1]$ is
  unaffected. Put
  $$ E_p(s)=(s+1)^m\prod_{i=1}^h(s+\lambda_i)^2,\quad m=2(d+3)+2. $$
  Polynomial division now gives
  $$ K_p(s)=\frac{P_p(s)-\int d\mu_p(y)/(s-y)}{E_p(s)},\quad
      \deg P_p<\deg E_p,\quad
      \mu_p(\{y\})=-E_p(y)\operatorname{Res}_y K_p\quad(y\ne-1) $$
  for the poles in $(-1,1]$, with no other masses. In particular
  the measure is positive. Normalize by the same maximum using
  the coefficient norm of $P_p$. In the limit $E=\lim E_p$
  is positive on $[0,\infty)$ and has fixed degree. Use $1/E(y)$
  in the pole removal on $(0,1]$ and $\mu(\{0\})/(sE(0))$ at zero.
  The divided difference remains bounded. The strict contradiction
  then follows exactly as there, with $K=0$ forcing the limiting
  polynomial and the limiting measure to vanish by their different
  orders at infinity.

This proves the uniform gap in centroid_stability.md with the
modified tangent scale minimized over rotations and capped at
one. If the scale vanishes the inputs align and $V_p=0$.
Conversely every aligned reciprocal mixture with the required
support has this property. Indeed the last term in the convolution
has index $p-k+\deg D$ with positive coefficient for $p-k>0$.
Equivalently the highest degree of the derivative numerator
before multiplication by $D$ is $p+\max_{W_k\ne0}(p-k)$ by the
reciprocal formula, including the single column $k=p$. Enforcing
the original degree gives exactly the stated list.

Run python3 -B centroid_exterior.py for finite rational checks.
No effective valence threshold or formal certification is asserted.
