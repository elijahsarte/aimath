# Complex exterior poles and a finite phase correction

OpenAI Codex. Informal extension of [centroid_exterior.md](centroid_exterior.md).
Fix $d,h\ge0$ and a compact set
$$ \mathcal C\subset\{c:0<|c|<1,\ c\notin(-1,0)\}. $$
For all sufficiently large $p$, every analytic at most $p$-valent
primitive satisfying
$$ F'=A(z)/((1-z)^{2p+1}D(z)),\qquad
 \deg A\le p+d,\quad D=\prod_{j=1}^h(1-c_jz),\quad c_j\in\mathcal C $$
satisfies every Goodman row. Equality for a nonconstant primitive
requires and is attained by precisely the aligned reciprocal mixtures
on $k\ge p-d+h$. Thus arbitrary fixed exterior poles away from the
negative ray are allowed. The threshold is existential.

The obstacle for complex poles is a limiting rational function of
unit modulus on the real diameter. Its phase need not be small. We
first rule out a nonconstant such limit by a separate scale.

## The limiting phase

Enlarge the denominator by its coefficient conjugate, multiplying
the numerator by the same factor. Work henceforth with a real
denominator, increasing $d,h$ accordingly and enlarging $d$ to
at least $h$ as before. Use the concentration proof of
centroid_exterior.md through the Stieltjes comparison.
The poles $-\lambda_j$ in $s$ now have $\Re\lambda_j>0$ and
$\lambda_j\notin[0,1]$. In the reflection replace the factors
$1-\lambda_j^2/s^2$ exactly as there, retaining only actual poles.
Conjugation is not used in this reflection. The poles are still
separated from the closed right half-plane, their reflections
avoid the interpolation interval, and the growth estimates at
zero and infinity and the atomic factor count are unchanged.

The normalized squared modulus of the resulting effective
$V_0(s)$ is rational in $z$. Every possible finite pole is outside
the slit $(-\infty,-1]$, and the squared Stieltjes mixture is
analytic off that slit. Consequently the squared modulus is
polynomial by continuation and then constant by positivity of
the coefficients in powers of $-z$. This no longer forces $V_0$
itself to be constant. Still, the spectral probability must be
$\delta_1$ and the limiting budget measure is $\delta_1$.
After rotating so $\sum W_k$ is positive, the input measure tends
to $\delta_1$ too. The limiting full transfer $B_{\rm lim}$ of
centroid_excess.md satisfies
$$ q B_{\rm lim}(s)=H(z),\qquad H H^\#=1,\quad H(0)=1,\qquad
 q=z/(1+z), $$
where $H$ is rational analytic and zero-free on a neighborhood of
the closed disk. Indeed the spectral formula gives
$B_{\rm lim}=C V_0(s)s/(s-1)$, with $C$ the leading constant at
infinity. The residue at $s=1$ fixes $H(0)$ and $V_0$ has neither
poles nor zeros on the closed disk by the constant product.
Write $H=\exp(i g)$ for real-coefficient analytic $g$ on a
slightly larger disk, normalized by $g(0)=0$.

## A scale independent of small perturbations

Suppose $H$ nonconstant and the normalized deficits are at most
$o(1/p)$. Use $V_p,R,K_p,C,B,B_*,C_*$ from
[centroid_residues.md](centroid_residues.md), with $d$ as now
enlarged. The degree of each numerator in $U=N/D$ is bounded.
We have
$$ V_p\to V=(H-1)/q,\qquad
 p(\mathcal R_p V_p-R(T_p))\to
 -(1-T)^2\mathcal A V(T)/4. $$
Here the first limit holds on the strips, and the output limit
is its evaluation at $T$. To check the correction use the same
small-$e$ and remaining column split as in (4)–(5) of
centroid_residues.md. Only $o(1/p)$ errors are needed now.
On small-$e$ columns the geometric correction has error
$O(e^{d+2}/p)$ on the enlarged disk, averaging to $o(1/p)$,
and elsewhere use the exact transfer with $\sum\nu_k=o(1)$
on that region. In particular the upper bounds require no
tangent scale. Also
$$ (C_*+\mathcal R_p V_p)/B_*\to H(T). $$
For $t>1$ this follows by convergence. For $t=1$ the budget
tends to infinity, the limiting output rotation in
centroid_diagonal.md satisfies $\omega H(0)=1$, and the
output-to-budget modulus tends to one by the deficit assumption
and $|C_*|\le B_*$.

The differential expression simplifies exactly:
$$ \mathcal A V=2H'+(1+z)H'',\qquad
 \Re\big(\overline{H(T)}\mathcal A V(T)\big)=-(1+T)g'(T)^2. $$
The first identity follows by differentiating
$V=(H-1)+(H-1)/z$. Thus the squared output inequality becomes
$$ 0\le (t_p+1)K_p(t_p)+
 ((1-T)^2(1+T)g'(T)^2/4+o(1))/p. \tag{1} $$

Use the partial fraction normalization of centroid_exterior.md
with $1/p$ replacing $\sigma^2/p$. The exceptional denominator
uses all the poles of the real $D$, including both members of
each conjugate pair. Consequently it is real and strictly positive
on $(-1,1]$. This preserves the sign of the weighted measure.
Write $N_0=\lim 1/(pL)$, $K=\lim K_p/L$ off the slit.

## Endpoints at finite phase

The normalized strip primitive $Y$ of centroid_shift.md has
$$ Y=q(C+R)-\partial H/p+o(1/p),\qquad
 \partial=(z/s)d/dz. $$
Indeed the normalized derivative is $q(C+R)+o(1/p)$ by the
same geometric and contour approximations as before, and its
limit is $H$. The primitive averaging gives the displayed
correction. As $\partial(HH^\#)=0$, we obtain
$$ YY^\#=q^2(C+R)(C+R)^\#+o(1/p). $$
On $s=iy$, $y>0$, $qB$ is real tending to one. Choose
$M=\log Y$ tending to $ig$ on the strip, using the log of
$Y/H$ near one. By $YY^\#\to1$ and the definition of $K_p$,
$$ \Im M_R(iy)/L\to\frac{1+y^2}{2y}\Re K(iy). $$
In fact $(M+M^\#)/2=\frac12\log(YY^\#)$ on the branch near zero,
so this does not require any smallness of $g$.

Use $b=(M(i\pi)+M(-i\pi))/2$ in the strip coordinate $\xi$,
and solve $\xi=\xi_j+(b-M(\xi))/p$ for
$\xi_j=i(-\pi+2\pi j/p)$, $0\le j\le p$.
The derivative bound gives a contraction in a disk of radius
$C_0/p$ about each center for some fixed $C_0$. The resulting
points are distinct since their defining equations have different
centers, even if disks overlap. For $1\le j<p$ all solutions lie
inside the strip. Indeed only finitely many indices at each end
need checking, and there the imaginary displacement is $o(1/p)$
since $M\to ig$ has equal imaginary parts at the endpoints.
The upper endpoint displacement satisfies
$$ \Re\Delta=\Im g(z)/p+o(1/p),\quad
 p\Im\Delta=-\Im M_R(iy)-\Im g(z)\Re(\partial g(z))/p+o(L). $$
Use Taylor expansion with $M'\to i\partial g$ and
$\Im\Delta=o(1/p)$, noting $L\ge1/p$. The lower endpoint has
opposite leading imaginary displacement. By valence,
$$ \Re K(iy)\le -2N_0\Im g(z)\Im(zg'(z))/(1+y^2). $$
Thus (1), the pole removal and the energy inequality apply
unchanged with $g$ in place of the small tangent. Its analytic
extension means all Fourier sums converge absolutely. Since
$g$ is nonconstant this contradicts normalization.

## Reduction after excluding the finite phase

Now $H=1$, hence $U\to2$. Use the tangent scale and proof of
centroid_exterior.md, with the following changes for the real
denominator $D$, whose coefficients in powers of $-z$ can now
have either sign. Put
$$ r=d+1-h,\qquad P_D(\theta)=\theta^h D(-1/\theta). $$
The real polynomial $P_D$ is uniformly strictly positive for
$0\le\theta\le1$, by compactness, the conjugate pairing and
exclusion of negative roots and zero reciprocal poles. In the
convolution defining $b_{d+1}$, if $a_r>0$ then
$$ b_{d+1}/a_r=P_D(\theta_x)+O(1/p) $$
uniformly, by the consecutive binomial ratios for each fixed shift,
using zero after exhaustion. Thus for large $p$ the weight is
positive and comparable to $a_r$; it vanishes exactly when
$a_r=0$. The shifted kernels are bounded linear combinations
of the old kernels with coefficients summing to one. Their
convergence is therefore unchanged. At $s=0$ the divisor is
$D_\infty(-1)>0$. For high coefficients of the tangent identity
one still has a single sign, since for $j>h+1$ and $0<\theta\le1$
$$ [z^j](1-z)D_\infty(z)/(1+\theta z)
   =(-\theta)^j(1+1/\theta)D_\infty(-1/\theta). $$
This again concentrates the limiting tail at $x=1$.
The residue and stability arguments then give exactly the same
contradiction as in centroid_exterior.md on the small scale.
Vanishing scale gives precisely the mixtures there, with the
**original** degree bound imposed after cancellation. Thus the
claimed classification follows.

Run python3 -B centroid_phase.py for exact rational tests of
the finite-phase correction and the signed tail convolution.
No Lean certification or explicit threshold is claimed.
