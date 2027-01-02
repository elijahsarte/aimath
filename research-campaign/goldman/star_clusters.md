# One zero-cluster radius for every Goodman row

OpenAI Codex. **Informal theorem, pending independent audit.**
For all sufficiently large integers $p$ there exists $\rho_p>0$
such that **all** Goodman inequalities hold simultaneously for
any analytic at most $p$-valent function $F=\sum b_j z^j$ in the
disk with $F(0)=0$ and $p$ zeros counted with multiplicity in
$|z|<\rho_p$. No hypothesis on the angular arrangement or
multiplicities of these zeros is needed. Thus for every $m\ge1$,
$$ |b_{p+m}|\le\sum_{i=0}^{p-1} D(p,p-i,p+m)|b_{p-i}|. $$
The radius may depend on $p$, not on $m$. The unrestricted
problem remains open.

Fix $p$ above the absolute thresholds of star_all.md and
star_annulus.md. For $m<2p$ use the finitely many radii from the
local transfer in tilted_laplacian.md and strict saturated equality
in star_all.md. We handle $m\ge2p$ uniformly. Constants below
can depend on this **fixed** $p$ but are independent of $m$.
Assume for contradiction a sequence of strict failures with all
$p$ zeros tending to zero. Dilate slightly to extend the functions
past the unit circle, keeping the failures. Use the normalization
of tilted_cluster.md
$$ F=z^p B H^{-2p},\quad B=\prod(1-\alpha_i/z)(1-\bar\alpha_i z),
 \quad H(0)=1,\quad H'(0)=-s\le0, $$
where $H$ is analytic and nonvanishing on the closed disk.
Thus $\sup|H|\le4$ and the energies below are bounded, by the
Blaschke comparison there. Write
$$ W=H-(1-z),\quad E=\sum_{n\ge1}(2n-1)|W_n|^2,
 \quad \eta=|1-s|+E,\quad
 \kappa=\sum |[z^j](B-1)|,\quad \theta=\sum_{j>0}|\Im B_j|. $$
Here $\theta\le\kappa\to0$. Write $D$ for the Laurent polynomial
obtained by taking the real part of every coefficient of $B$.
It is symmetric, and $B,D$ tend to one on every fixed closed
annulus about the unit circle.

## Controlling the real modes without assuming near equality

We first establish
$$ 1-s\ge c\eta-C\theta^2,\qquad
 |\Re W_n|\le C^n(\eta+\theta^2). \tag{1} $$
Use the matched area inequality (1) of tilted_window.md, with
$g=H$. More explicitly, for any polynomial $\psi$ vanishing
at zero with derivative between $1/2$ and $3/2$ on $[0,20]$ and
first three derivatives bounded by two there,
$$ Q_\psi(H)\ge -C(\kappa E+\theta\sqrt E). $$
Indeed extend $D$ in the variable $x=2-z-z^{-1}$ constantly
past 20, use $t=D(y)/y^p$ to calibrate the decreasing radial
weight $\psi(y)$ and solve $B k^p=D(q k)$ where $q=|H|^2$.
Then $k\to1$ uniformly and $qk<20$. The multiplier difference
$(\psi(qk)-\psi(q))/q$ has size
$O(\kappa |W|+\theta)$ with gradient
$O(\kappa(|W|+|W'|)+\theta)$ on the disk extension as in
tilted_cluster.md. The constants are uniform by the three
derivative bounds and the implicit equation. The harmonic trace
estimate there applies with bounded $E$, including the term
against $|W|^2$ by the uniform multiplier bound $O(\kappa)$.
There is no need for $W\to0$.

Taking $\psi(x)=x$ gives $2(1-s)-E\ge-C(\kappa E+\theta\sqrt E)$.
Absorption proves the first part of (1), including when $s>1$.
For the second use the polynomial $f_n$ with first variation
$DQ_{f_n}(1-z)[W]=\Re W_n$. It exists by the triangular solve
of tilted_cluster.md with
$2(j w_{j-1}-(j-1)w_j)=\mathbf1_{j=n}$ and $w_n=0$.
Here $f_n(x)=x(w_0+\sum_{l\ge1}w_l(z^l+z^{-l}))$ and
$|w_j|\le1$. Its first three derivatives on $[0,20]$ cost at
most $C^n$ by the recurrence for $z^l+z^{-l}$. Take
$\psi=x\pm C^{-n}f_n$ with $C$ large. The Taylor remainder
after linearization at $1-z$ costs $O(E)$ uniformly for these
tests. To see this, write
$Q_\psi(H)=\int_{\partial}\psi(q)-2\int_{\mathbb D}\psi'(q)|H'|^2$
with normalized measures. The term containing $|W'|^2$ costs
$O(E)$; the remaining errors cost integrals of
$O(|W|^2+|W||W'|)$ in the disk and $O(|W|^2)$ on its boundary.
Since $Q_\psi(1-z)=0$, both signs now give (1).

Consequently for $L_H=-2\log H$, $P=-2\log(1-z)$ the real
coefficients of $L_H-P$ are bounded by $C^n(\eta+\theta^2)$
and the imaginary ones by $C^n\sqrt E$. Indeed on a sufficiently
small fixed circle expand the logarithm at $1-z$. Its linear
term has those bounds by (1), and its remainder costs $O(E)$
there. The first mode is real with difference $2(s-1)$.

## Construct the comparison on a small circle

Choose a small fixed $0<a\le10^{-5}$, depending only on $p$.
On $a\le|z|\le1$ write
$$ L=L_H+p^{-1}\log B,\quad
 P_* = P + p^{-1}\log(D/d),\qquad
 d=\exp([z^0]\log D). $$
The small Laurent factors use logarithms near one. Their
contributions have zero mean, since $[z^0]\log B=0$ by its
product. Also $d=1+O_a(\theta^2)$, since the term linear in
$B-D$ in $\log B-\log D$ is antisymmetric. On fixed annuli the
real coefficient part of this difference costs $O_a(\theta^2)$,
the imaginary coefficient part $O_a(\theta)$, also with any
fixed number of derivatives. The profile of $\Re P_*$ on every
circle in the annulus is decreasing in angle on $[0,\pi]$.
Indeed the derivative in cosine of $\Re P$ is at least $a/2$,
and that of the Laurent correction tends uniformly to zero by
evenness and two angular derivatives.

We claim that on radius $a$, for every set of angles of length $2x$,
$$ \tfrac12\int_{-x}^x\Re P_* -
   \tfrac12\int_E\Re L\ge(c_a\eta-C_a\theta^2)\sin x. \tag{2} $$
For the centered arc itself, the first mode contributes
$2(1-s)a\sin x$ before the small Laurent error. All higher
modes of $L_H-P$ cost $O(a^2(\eta+\theta^2))\sin x$ by (1)
and $|\sin(nx)|\le n\sin x$. The Laurent real error costs
$O_a(\theta^2)\sin x$ by mean zero and the shorter complementary
length. The estimate follows by taking $a$ small enough.

For $s<1/2$ one can compare arbitrary sets directly with the
first mode alone. Its top arc is centered since $s\ge0$ and
the remaining modes cost $O(a^2)+o(1)$ times $\sin x$ by mean
zero. Here $\eta$ is bounded and $1-s>1/2$.

For $s\ge1/2$ the even part of $\Re L$ has derivative in cosine
at least $a/2$ on this circle. This follows from its leading
$2sa$ and the uniform $O(a^2)$ higher-mode derivative of
$\Re L_H$, plus $o(1)$ for the Laurent part. The odd part is
bounded by $b|\sin t|$ at angle $t$, with
$b=O(a^2\sqrt E)+O_a(\theta)$, since the first $L_H$ mode is real.
The gain in replacing the centered arc by any other set is
$O(b^2/a)\sin x$. For clarity, subtract the even height at $x$
and account for the symmetric difference. At $t\in[0,\pi]$ or
its reflection the possible gain density is at most
$$ (b\sin t-(a/2)|\cos t-\cos x|)_+. $$
It is supported within $C b/a$ of $x$ because
$|\cos t-\cos x|\ge |t-x|\sin t/\pi$ by the half-angle formula
and concavity. Its size is at most $b(\sin x+C b/a)$.
The symmetric difference has length at most both $C\sin x$
and, on this support, $C b/a$. This proves the gain bound.
The resulting $O(a^3 E)$ term is absorbed by taking $a$ small
before letting $\kappa\to0$. This proves (2).

## Propagation to the saddle

Set $P_0=P_*+K_a\theta^2 z$, choosing $K_a$ fixed large enough
that (2) with $P_0$ has right side $c_a\eta\sin x$.
The angular profile remains decreasing. On the strip
$\log a\le t\le0$, compare the centered half-integral of
$t+\Re P_0$ with the maximal half-integral of $t+\Re L$.
The former is harmonic and the latter subharmonic by the argument
of star_growth.md. The sides agree by zero means. The first
outward derivative is at least $\pi$ since the symmetric
$\log D$ has zero radial derivative at the circle. The second
one is at most $\pi$ by the same angular flux argument using
$\log|F|/p$. This flux bound uses only the $p$-valence, even
though the logarithm is taken just on the annulus. If the
boundary modulus is constant, the maximizing set need not be
unique. The left derivative is still bounded above by the full
average derivative times $x/\pi$, since the supremum on all
inner circles dominates the angular mean times $x$ and equals
it on the boundary. A constant profile on an interior circle
also causes no difficulty for subharmonicity since a single
moving centered arc touches there.

Subtract the harmonic minorant
$c_a\eta\sin x\cosh t/\cosh(\log a)$ and use the same minimum
principle as in star_growth.md. Thus (1) of star_annulus.md holds
and its height deficit satisfies $\delta\ge c'_a\eta$. The
additional smallness condition on the reference there holds
eventually since $p$ is fixed and $\kappa\to0$. In particular
for $N={2p+m-1\choose m}$,
$$ |b_{p+m}|/N\le [z^m]e^{pP_0}/N-c''_a\eta. \tag{3} $$
Indeed $\eta$ is bounded, and the reference coefficient divided
by $N$ tends to one uniformly, either by the integral estimate
there or by Cauchy on $v=m/(2p+m)$ against the model absolute
integral, whose ratio to its signed integral is bounded.

## Pay for the correction using the initial coefficients

Let $d_i=b_{p-i}$ for $0\le i<p$, $h=\sum_{i>0}|\Im d_i|$,
$\lambda_i=D(p,p-i,p+m)/N$. For fixed $p$ all $\lambda_i$ stay
between strictly positive constants by their product formula.
Since $e^{pP_0}=(1-z)^{-2p} (D/d)\exp(pK_a\theta^2 z)$,
replacing the last two normalizing factors $1/d$ and the
exponential by one costs $O_a(\theta^2)$ in the normalized
coefficient, by the same absolute integral bound. The resulting
$z^p D(1-z)^{-2p}$ is a polynomial in Koebe, hence satisfies
signed interpolation as in tilted_window.md. Its initial
coefficients differ from $\Re d_i$ by at most
$$ C_a\big(\kappa(\eta+\theta^2)+\theta\sqrt E\big). $$
Indeed the nonpositive modes of $B e^{pL_H}$ only use its
constant analytic term and negative modes of $B$. The real
analytic changes through order $p$ cost $O(\eta+\theta^2)$
and imaginary parts $O(\sqrt E)$ by (1) and finite convolution.
Absorb a small multiple of $\eta$ in (3), giving
$$ |b_{p+m}|/N\le \sum_i(-1)^i\lambda_i\Re d_i-c\eta+C\theta^2. $$

For $i>0$, $|d_i|\le C\kappa$, and the negative modes of
$B=z^{-p}FH^{2p}$ give $\theta\le C(h+\kappa\sqrt E)$ as in
tilted_cluster.md. For $\kappa>0$ the slack in passing to
$\sum_i\lambda_i |d_i|$ is at least $c h^2/\kappa$ by
$|z|-|\Re z|\ge(\Im z)^2/(2|z|)$ for nonzero $z$. It therefore
absorbs $C\theta^2$ together with the remaining $c\eta$ for
small enough $\kappa$. When $\kappa=0$ no correction is needed.
This rules out all strict failures, proving the informal theorem.

Run python3 -B star_clusters.py for auxiliary exact checks.
No quantitative cluster radius or threshold is claimed, and
the analytic arguments have not been verified in Lean.
