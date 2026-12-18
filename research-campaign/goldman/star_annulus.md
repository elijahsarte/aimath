# Uniform angular estimates on an annulus

OpenAI Codex. Informal extension lemma for star_all.md. It permits
a Laurent factor tied to a nonsaturated zero configuration. All
constants in the lemma, including the threshold on $p$, are absolute.

Fix $0<a\le10^{-5}$ and let $L,P_0$ be single-valued analytic on
$a\le |z|<1$, with equal real constant term, which we take to
be zero. Suppose $P_0=P+S$, where $P=-2\log(1-z)$ and $S$ has real
Laurent coefficients, has absolute value at most $.001$ on
$1/4\le |z|\le 2$, and is analytic on that closed annulus. Require also
$p\|S\|_\infty\le\epsilon_0$ on that annulus for a sufficiently
small absolute constant. Suppose
also that for every $a\le r<1$ and every angle set of measure $2x$,
$$ \tfrac12\int_E \Re L(re^{i\theta})\,d\theta
 \le \tfrac12\int_{-x}^x\Re P_0(re^{i\theta})\,d\theta. \tag{1} $$
Assume the right side always uses a decreasing angular profile on
$[0,\pi]$. For $v=m/(2p+m)\ge1/2$, positive integers $p,m$, put
$\delta=P_0(v)-\max_{|z|=v}\Re L(z)$. For all sufficiently large
$p$ we claim
$$ |[z^m]e^{pL}|\le e^{-p\delta/4}[z^m]e^{pP_0}. \tag{2} $$
Here the coefficients are Laurent coefficients and the right
side is positive. The coefficient comparison does not require
an angular profile for $L$ itself.

## Positive annular harmonics

We verify the only substantial change in star_all.md, the kernel
estimate (4) there. For the angle $u$ use the same $A_u$ with
$P_0$ in place of $P$. Its real Laurent coefficients have zero
constant term. Its analytic primitive with respect to $dz/z$
has nonnegative imaginary part on the upper half annulus by (1).
Let $h_n$ be the sine coefficients of that imaginary part at the
unit circle, $l_n$ those at $a$. For the outer boundary take limits
from below for each coefficient, which exist by the Laurent series.
For both boundaries $|h_n|\le n h_1$, $|l_n|\le n l_1$ by
positivity. Moreover $h_n$ are the moments against
$\sin(nx)/\sin x$ of a positive measure of mass $h_1$, as in
star_all.md. Solving for the two Laurent coefficients gives
$$ A_u(z)=\sum_{n\ge1}n
 \frac{h_n(z^n-a^{2n}z^{-n})+l_n a^n(z^{-n}-z^n)}
      {1-a^{2n}}. \tag{3} $$
This follows by taking sine coefficients, independently of any
boundary regularity. All series converge normally in the annulus.

Write $q=1-v$. The pure outer sum $\sum nh_n z^n$ has the kernel
(3) of star_all.md. At $z=v$ its value $Y$ is at least $q h_1/32$,
by the minimum over the support. The outer correction in (3) has
absolute value at most $Y/4$. The inner sum has value at least
$aq l_1/2$. Indeed $v^{-n}-v^n\le 2n q 2^n$ by factoring
$1-v^{2n}$, and $v^{-1}-v\ge q$. Thus the absolute values
of the outer correction and the inner tail are bounded respectively
by $4q h_1\sum_{n\ge1}n^3(2a^2)^n$ and
$4q l_1\sum_{n\ge2} n^3(2a)^n$.

For $z=v e^{iqt}$ and complex perturbations of $t$ by at most
$1/8$, $|z|\ge1/3$ and $|z^{-n}-z^n|\le Cn3^n q(1+|t|)$
using $|1-z|\le Cq(1+|t|)$. Hence the same correction and the
whole inner series are bounded by $C(Y+aql_1)(1+|t|)$.
The pure outer series is bounded by $CY(1+|t|)^5$ as before.
Cauchy differentiation gives exactly (4) of star_all.md with
absolute constants.

## Scaled comparison

Rotate $L$ as before and normalize its constant term to zero by
subtracting an imaginary constant. In the notation of star_all.md,
replace $P$ throughout by $P_0$. On the scaled circle the new
$k$ differs from the old one by at most $.002$ everywhere and by
$C\|S\|_\infty q^2 t^2$ near zero by the real coefficients.
More explicitly Cauchy estimates at radius $1/5$ give
$|(z\partial_z)^2 S|\le .055$ on $1/2\le|z|\le1$.
Consequently $k\ge\tfrac12\log(1+t^2/5)$ and $k\le C t^2$
on $|t|\le1$, and the same lower bound holds elsewhere.
Equation (2) of star_all.md follows as there. The angular
derivative at zero of the maximizing $L$ remains zero. Thus the
bounds (4)–(6), including (5) for the imaginary part, are unchanged.
For (7) use $H=128$ so that the integrable power and tail saving
are unchanged. Estimate (8) also holds with the new $k$.

We need a lower bound on the model integral $J$. Use the stated
smallness condition $p\|S\|_\infty\le\epsilon_0$.
The change from the old integral is at most
$(e^{2\epsilon_0}-1)\int e^{-p k_{\rm old}}dt$ by the exponential
series. Hence $J$ is still comparable to $1/\sqrt p$ and positive
by conjugation. For $p\delta$ larger than an absolute constant
$C_0$, (2) of star_all.md and the bound on $J$ prove (2) here,
since $C e^{-p\delta/2}\le e^{-p\delta/4}$. For $p\delta\le C_0$
the final argument there yields ratio at most
$e^{-p\delta}(1+C\sqrt p\,\delta)\le e^{-p\delta/4}$ for $p$
large enough. At $\delta=0$, (3) forces $Y=l_1=0$ at the maximizing
angle. Then $A_0$ vanishes identically. The estimate (5) follows
also at zero by taking arbitrarily small positive upper bounds
for $\delta$, so equality of the normalized profiles holds.
This proves (2).

Run python3 -B star_annulus.py for exact checks of the Laurent
inversion, correction bounds and angular constants. Proof informal.
