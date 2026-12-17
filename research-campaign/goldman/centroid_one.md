# Arbitrary fixed excess degree with real coefficients

OpenAI Codex. Informal theorem relying on the asymptotic concentration
lemma in [centroid_excess.md](centroid_excess.md).

Fix any integer $d\ge1$. For every sufficiently large integer $p$,
every at most $p$-valent
analytic primitive with real Taylor coefficients
$$ F'=A(z)/(1-z)^{2p+1},\qquad \deg A\le p+d $$
satisfies every Goodman row. There are no conditions on the roots, coefficient signs or their
dependence on $p$. For complex coefficients at $d=1$ we obtain a necessary
second-order concentration law, leaving one exceptional perturbation. The threshold is existential.
The argument analyzes a hypothetical failure on its own scale, which
can be arbitrarily small.

## Exact even comparison

Use the notation of centroid_excess.md. Assume failures
along $p\to\infty$ and normalize $\sum|W_k|=1$, rotating the output
so $C_n>0$ in the failing row. Set $x=k/p$, $t_p=n/p\to t\in[1,\infty]$,
$z_s=(s-1)/(s+1)$, and write
$$ a_j=\binom{2p}{p-k-j}/\binom{2p}{p-k},\qquad
 G_k(z)=2+(1-z)\sum_{j\ge1}(-z)^{j-1}a_j, $$
where the out-of-range binomials vanish. Let $F_*$ replace the free
polynomial $U$ by $\sum W_k G_k$. This comparison is not required to
be $p$-valent. Its derivative numerator is reciprocal about degree
$(2p-1)/2$. Indeed for one column the Laurent polynomial
$$ (1-z)\sum_{j\ge0}(-1)^j a_j z^{-j-1}+G_k(z) $$
is invariant under $B(z)\mapsto B(1/z)/z$. Hence the primitive
is even in $s=(1+z)/(1-z)$, and a polynomial in $u=(s^2-1)/4$.
This follows by substituting in the derivative, which becomes an
odd polynomial of degree at most $2p-1$ in $s$.

For $\mathcal R_p[z^j]=r_j$ as in centroid_excess.md,
$$ \mathcal R_p G_k=1+\frac{n+p}{n+k}. $$
To see this, put $m=p-k$, $N=n+p-1$. The needed identity
$\sum_{j\ge1}(-1)^{j-1}a_j(r_{j-1}-r_j)=m/(n+k)$ follows by
telescoping. Indeed for $b_j=a_j r_j$, put
$c_j=(m-j)b_j/(n+k)$ and note
$a_{j+1}(r_j-r_{j+1})=c_j+c_{j+1}$ by the consecutive ratios
$a_{j+1}/a_j=(m-j)/(2p-m+j+1)$ and $r_{j+1}/r_j=(N-2p-j)/(N-j)$
within the summation range. Thus $F_*$ sends each $W_k$ to its full
normalized Goodman weight $B_{t_p}(x)=2t_p(t_p+1)/(t_p^2-x^2)$.

Put $V_p=U-\sum W_k G_k$ and
$\eta_k=|W_k|-\Re W_k\ge0$. Actual failure requires
$$ \Re\mathcal R_p V_p>\sum B_{t_p}(k/p)\eta_k.\tag{1} $$
Write
$$ V_p(z)=D_p(z)-(-z)^d(1-z)\sum W_k a_{d+1} R_{pk}(z),\qquad
 R_{pk}=\sum_{j\ge0}(-z)^j a_{j+d+1}/a_{d+1}, $$
where $D_p$ has degree at most $d$ and terms with $a_{d+1}=0$ are
omitted. By centroid_excess.md, $\sum |W_k|\delta_{k/p}\to\delta_1$,
$\sum W_k\to1$, and $U\to2$ (the chosen output phase is fixed).
In particular $D_p\to0$ and the following scale tends to zero:
$$ \rho=\max\left(\sum\eta_k,\sum |W_k|a_{d+1},
 \|\Re D_p\|,\|\Im D_p\|^2\right), $$
where norms use maximum absolute coefficients and real or imaginary
parts apply to coefficients. By (1), $\rho>0$.

Take subsequential limits, writing $\sigma=\sqrt\rho$,
$$ \Re D_p/\rho\to D,\quad \Im D_p/\sigma\to P,\quad
 \sum\eta_k\delta_{k/p}/\rho\to\eta,\quad
 \sum |W_k|a_{d+1}\delta_{k/p}/\rho\to\gamma,\quad
 \sum\Im W_k/\sigma\to\alpha. $$
Here $\eta,\gamma$ are finite positive measures, and $D,P$ are real
polynomials of degree at most $d$. By Cauchy–Schwarz using
$(\Im W_k)^2\le2|W_k|\eta_k$, the scaled imaginary input measures
converge to $\alpha\delta_1$, have bounded variation, and
$\eta(\{1\})\ge\alpha^2/2$. The last inequality follows by
restricting to shrinking neighborhoods of 1. Put
$\theta_x=(1-x)/(1+x)$ and $\beta=\gamma-\theta_x^{d+1}\eta$.

The limiting real coefficient correction is
$$ V(z)=D(z)-(-z)^d(1-z)\int\frac{d\beta(x)}{1+\theta_x z}. $$
Indeed $a_{d+1}\to\theta_x^{d+1}$ uniformly in $k$, and
$R_{pk}(z_s)\to1/(1+\theta_x z_s)$ on the compact strip arcs and
their sufficiently small complex neighborhoods in
[centroid_poisson.md](centroid_poisson.md). This is the same
coefficient estimate with binomial index $p-k-d-1$ and moving pole
$-1/z_s$. The reciprocal coordinate has the same $u$, so the crossed
residue remains exponentially small. In the endpoint regime $k/p\to1$
the geometric series bound suffices. Thus on these sets
$\Re_{\rm coeff}V_p/\rho\to V$ and
$\Im_{\rm coeff}V_p/\sigma\to P$. The latter uses the bound
$\sum a_{d+1} |\Im W_k|\le \sum a_{d+1} |W_k|\le\rho$.

Also $\Re\mathcal R_p V_p/\rho\to V(z_t)$. For finite $t$, the
$r_j$ have a uniform geometric majorant along the subsequence.
For $t=\infty$, the absolute value of
$\mathcal R_p[z^d(1-z)R_{pk}]$ is at most $r_d-r_{d+1}\to0$ by
alternating signs and decreasing positive differences of binomials.
Consequently (1) implies
$$ V(z_t)\ge\int B_t(x)\,d\eta(x),\tag{2} $$
using truncation for $t=1$. In particular $\alpha=0$ when $t=1$.

## Phase comparison on the perturbation scale

Fix $T>0$, $u=R e^\xi$ with $R=(1+T^2)/4$, and use the slit
coordinate $s=\sqrt{1+4u}$ from centroid_poisson.md. Define
$$ E_p=2p(F_*(z_s)-F_*(z_{s_*}))/u^p,\quad
 Y_p=2p(F(z_s)-F(z_{s_*}))/u^p, $$
where $u_*=R e^{-2h}>1/4$ is positive and $h>0$ is fixed small.
These converge to 2 on the strip $|\Re\xi|\le h$, $|\Im\xi|\le\pi$,
and on a slightly larger neighborhood by the same integral formula.
Indeed the selected branch continues past each endpoint of the
imaginary interval, and the normalized column estimates used above
hold throughout. In particular the derivative comparison for $F_*$
is bounded for all columns and tends to 2 for $k/p\to1$. By taking
real and imaginary coefficient parts separately, the imaginary
coefficient part of $E_p$ divided by $\sigma$ tends to $2\alpha$.
Also $Y_p-E_p$ after taking real and imaginary coefficient parts and
dividing respectively by $\rho$ and $\sigma$ tends to
$(1-1/s)V(z_s)$ and $(1-1/s)P(z_s)$, respectively. All these claims
hold locally with derivatives by Cauchy estimates. For clarity the
coefficient parts in the strip are the symmetric decomposition using
$g(\xi)\mapsto\overline{g(\bar\xi)}$.

Take the logs near 2. The real coefficient part of
$\log Y_p-\log E_p$ divided by $\rho$ converges to
$$ \frac{1-1/s}{2}\bigl(V(z_s)+\alpha P(z_s)\bigr)
       +\frac{(1-1/s)^2}{8}P(z_s)^2.\tag{3} $$
This follows by expanding the log ratio through degree two. In
particular the terms from the imaginary coefficient perturbation
must be retained even if the limiting input phase is real.

The imaginary part of (3) at $s=iT$ is nonpositive. Otherwise the
imaginary parts of $\log Y_p$ at $\xi=\pm i\pi$ differ by at least
$c\rho$ in increasing order, since $E_p$ is periodic and the real
coefficient part gives half of this difference. To justify the
resulting contradiction even for arbitrarily tiny $\rho$, set
$M=\log Y_p$, $b=(M(i\pi)+M(-i\pi))/2$, and solve
$$ \xi=\xi_j+(b-M(\xi))/p,\quad
 \xi_j=i(-\pi+2\pi j/p),\quad 0\le j\le p. $$
The maps are contractions in closed disks of radius $1/p$ about
$\xi_j$ for large $p$ since $M\to\log 2$ with derivatives. At the
two ends the displacements $\Delta$ are $O(\sigma/p)$ since the
endpoint values of $M$ differ by $O(\sigma)$. On the horizontal
lines through these endpoints, $\Im M'=O(\sigma)$ by periodicity
and the real coefficients of the symmetric part of $E_p$, together
with $Y_p-E_p=O(\sigma)$. Thus
$$ p\Im\Delta=\Im(b-M(\xi_j))+O(\rho/p)+O(|\Im\Delta|). $$
The end solutions therefore lie strictly inside the open strip.
These $p+1$ distinct points map to the same value by exponentiation,
contrary to valence. This proves the phase assertion.

## The sign beyond the free degree

For $\Re s>0$ define
$$ K(s)=\frac{V(z_s)+\alpha P(z_s)+(1-1/s)P(z_s)^2/4}{s+1}. $$
Since $1+i/T=i(1-iT)/T$, the phase assertion says $\Re K(iT)\le0$,
and by symmetry this holds on both rays. At zero the singular
coefficient is
$$ c=\lim_{s\to0}sK(s)=-\beta(\{0\})-P(-1)^2/4. $$
This limit is uniform in the closed right half-plane, by dominated
convergence using $|s/(s+x)|\le1$ and separating a small nonatomic
remainder near zero. At infinity $K=O(1/s)$. Consequently
$$ \Re(K(s)-c/s)\le0\qquad (\Re s>0). $$
Indeed on a small semicircle of radius $a$ the real part is
$o(1/a)$ from above, absorbed by $o(1)\Re(1/(s+a))$ since the latter
kernel equals $1/(2a)$ there. Apply the maximum principle, sending
the outer radius to infinity then $a$ to zero. Unless $K=c/s$
identically the inequality is strict on the positive ray and stays
strict after multiplication by $s+1$ even at infinity, by the Hopf
boundary lemma in the coordinate $1/s$ (the functions extend near
infinity).

Combine with (2) at $s=t$, by limits if $t=\infty$. This gives
$$ 0\ge\int B_t\,d\eta+\alpha P(z_t)
   +(1-1/t)P(z_t)^2/4-(1+1/t)c. $$
The atom at zero contributes $2(1+1/t)\eta(\{0\})$, more than
enough to absorb $c\le\eta(\{0\})-P(-1)^2/4$. For $t>1$ the atom
at one contributes at least $t\alpha^2/(t-1)$, completing the square
with the two $P(z_t)$ terms. At $t=1$ both these terms vanish since
$\alpha=0$. Thus equality holds, $\eta$ is supported at one with
mass $\alpha^2/2$, $\beta=\gamma\ge0$, $P(-1)=0$, and $c=0$.
In particular $K\equiv0$.

For real data we can normalize with real output phase, so $P=0$ and
$\alpha=0$. Thus $\eta=0$ and the identity $K=0$ gives
$$ 0=D(z)-(-z)^d(1-z)\int\frac{d\gamma(x)}{1+\theta_x z}. $$
The coefficient of $z^{d+1}$ is
$(-1)^d\int(1+\theta_x)\,d\gamma(x)$. Its vanishing forces
$\gamma=0$, whence $D=0$. This is impossible since the defining
maximum for $\rho$ ensures at least one of
$\eta([0,1]),\gamma([0,1]),\|D\|,\|P\|^2$ equals one. This proves
the real-coefficient theorem.

For complex data, specialize now to $d=1$. Write $P(z)=a(1+z)$ with $a$ real. Substituting $z=z_s$ gives
$$ 0=D(z)+\alpha P(z)+z(1-z)\int\frac{d\gamma(x)}{1+\theta_x z}
     +\frac{a^2}{2}z(1+z). $$
Its linear and constant coefficients are free, but the quadratic
coefficient only gives $a^2/2=\int(1+\theta_x)\,d\gamma$. The
cubic coefficient forces $\int\theta_x(1+\theta_x)\,d\gamma=0$.
Hence $\gamma$ is supported at one. The quadratic equality alone
does not exclude a nonzero boundary atom.

For complex data the same contradiction applies if $a=0$.
Consequently any sequence of complex violations necessarily has,
after passage to the subsequence and normalizations above,
$$ a\ne0,\quad \gamma=\frac{a^2}{2}\delta_1,\quad
 P(z)=a(1+z),\qquad \alpha=-(1-1/t)P(z_t)/2,\qquad
 D(z)=-\alpha P(z)-a^2 z. $$
This is a necessary condition only. The possibility of a surviving
imaginary tangent must be addressed before claiming a theorem for
arbitrary complex inputs.

Run python3 -B centroid_one.py for 15,136 exact reciprocal transfer
checks, 2,475 rational scalar identities and 1,330 higher tail checks. The strip phase argument,
compactness and asymptotic implications remain informal.
