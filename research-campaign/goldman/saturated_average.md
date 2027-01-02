# Three moments of the recurrence weights

OpenAI Codex. Informal extension of saturated_mean.md. For any
analytic at most $p$-valent $F=z^p+O(z^{p+1})$ on the disk, $p\ge2$,
$$ |[z^{p+j}]F|\le{2p+j-1\choose j},\qquad
 j\ge1,\quad4(j-1)\le2p-1. $$
Equality holds precisely for rotated Koebe powers. We continue
to work with the arithmetic mean of squared normalized ratios.

## Weight moments

Take $u=1/5$ with $D=2p-1,w_i,\lambda_i$ from saturated_mean.md.
Put $a_i=w_i/u$. Since D is odd it satisfies $D\ge4(j-1)+1$.
Thus with $t_i=(i-1)/(j-3/4)$ we have
$$ a_i\le a(t_i)=5t_i/(4+t_i),\qquad
 \lambda_i\le L(t_i)=a(t_i)(1-a(t_i)/10). $$
Three bounds on arithmetic means are
$$ \overline\lambda < A=.51,\quad
 \overline{\lambda^2}< B=.325,\quad
 \overline{\lambda a^2}< C=.275. $$
Check these directly through $j=179$ for the increasing
majorants $L,L^2,La^2$. Above this, majorize at $(i-1)/(j-1)$.
Dropping the last term leaves a lower Riemann sum. After restoring
the last term each mean is at most the integral plus $1/180$.
A 1000-step upper Riemann sum suffices for the integrals.

## Modulus bootstrap and phase

Below $r=.91$ inclusive the first area Cauchy induction works.
On each interval $R\le r\le X$ above it put $w=u/m$, with
$m$ computed by modulus(R) in saturated_average.py. As before
let $b$ denote the square root of size(w,u=u), rounded upward.
If $|q_l|\ge m$ for earlier indices, then
$|q_i-r|\le b\sqrt\delta$. We can also use this last bound on
each earlier ratio. To maintain the modulus inductively, use
$$ \Re b_2\le \delta(1+r^2)/(4r^2) $$
from the second area deficit. Thus the real downward shift
is at most
$$ (1-R^2)\left((2-u)w(1+R^2)/(4R^2)+
   1.02 b\sqrt{\text{size}(w,\mathrm{phase},u=u)}/m\right)
 +\sqrt{(1-R^2)\text{size}(w,3,u=u)}. $$
The function checks that this is at most $R-m$ directly, after
choosing a rational candidate by five or fewer iterations. Here
$1.02$ is the verified conversion factor from sine of argument
to distance on the unit circle. This proves $|q_i|\ge m$, with
$\Re q_i>0$, throughout the induction.

Let $v\ge w$, let $U,V$ be the upward-rounded norms of saturated_mean.md
at $v$, and take $\phi=1.02UV/m$. Since $\lambda_l$ for earlier
indices is bounded by $a_i(1-a_i/10)$, in the following estimates
we use $\lambda_i$ **enlarged** to $L(t_i)$ for every $i$.
Consequently $|q_i-r|^2\le\lambda_i^2 U^2\delta$ and the phase
cost is $\lambda_i^2\phi\delta$, using
$|q_l-r|\le\lambda_i U\sqrt\delta$ for all $l\le i$.
The uniform conversion factor remains justified by the original
$b$ bound. The tail beginning at degree four costs only
$\lambda_i a_i^2$ times the previous unscaled Cauchy tail since
the exact successive ratios after degree two are bounded by
$w_i(l+1)/l$ before dividing by $m$.

## Averaged cost

Write $P$ for an upper bound on $\overline{\Re(q_i-r)}/\delta$.
We need $2P+BU^2<1$. For the 63 intervals between $.91$ and
$.99935$ use $v=w$. Direct Cauchy gives $P=AU/\sqrt{1-X^2}$.
Above $.963$ we can alternatively use
$$ P=A\,\mathrm{cubic}(R,v,t_*)+B\phi+
    C\sqrt{\text{size}(v,4,u=0)/(1-X^2)}, $$
where cubic is the same concave maximum from saturated_mean.md
and $t_*$ is the angular bound in saturated_seventh_window.md.
The angular argument applies unchanged above $.998$ since its
inequalities are checked over each interval, including the first
area bound on the ratio used in the Young saving. The smallest
squared-mean margin exceeds $.0056$.

For $r\ge.99935$ take $v=.202,M=4.17,\rho=.037$.
The first two Abel partial sums, of orders two and three, are
bounded by cubic with the original $9.5$ second loss. In particular
they do not require the angular bound here. In orders 4 through 33
use the signed kernels of saturated_mean.md with saving $.27$,
cap $.72$ and row allowance $.95(2i-1)$, except 5 for row one.
Direct row computations cover $i<38$, with the same grouped
estimate as before above. The third radial derivative bounds
are 13 and 14 and the second mixed bound is 2.7. The norm allowances
are $.59,.34,.83,.42$ with $\eta=.019$. From order 34 onward
the tail bound $.0002$ holds using the actual geometric ratio
below $.55$. The maximum cost through Abel summation, excluding
phase and before multiplying by $A$, is below $.799$. Including
$B\phi$ gives squared-mean margin over $.125$. Finish by AM–GM
and the same zero-deficit argument as before.

Run python3 -B saturated_average.py for the rational certificates.
saturated_mean.py has optional arguments on its matrix checker,
and its original replay still passes. No Lean promotion.
