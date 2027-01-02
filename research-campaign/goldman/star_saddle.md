# Saturated Goodman in every fixed linear window at large valence

OpenAI Codex. Informal theorem. **For every finite $C>0$ there
exists $p_0(C)$ such that for every $p\ge p_0(C)$ and
$1\le m\le Cp$, any analytic at most $p$-valent function
$F=z^p+O(z^{p+1})$ in the disk satisfies**
$$ |[z^{p+m}]F|\le {2p+m-1\choose m}. $$
Only rotated Koebe powers attain equality. In particular any
sequence of saturated failures with $p\to\infty$ must have
$m/p\to\infty$. This includes ratios not covered by the
finite-valence window of saturated_prefix.md. The proof here
does not require that window.

Use the notation of star_growth.md. Thus $F=z^p\exp(pL)$ with
$L'(0)=2s\ge0$, $P=-2\log(1-z)$, $e=1-s$. If $e=0$ the first
area identity gives Koebe. Assume $e>0$. We show how to compare
the **exact** coefficient integrals after shifting their saddle.
A separate asymptotic error term for each integral would not work,
since $e$ can be arbitrarily small even at fixed $p,m$.

## The moving saddle

Write $v=m/(2p+m)$, $a=m/p=2v/(1-v)$, so $0<v\le b=C/(2+C)<1$.
Take any $b<R<1$ and use the sup norm on the closed disk of radius
$R$ for functions $L$ analytic inside and continuous up to the circle
with $L(0)=0$. All constants in this section may depend on $b,R$.
For $L$ in a uniform complex neighborhood of $P$ there exists a
holomorphic choice of $w=w(v,L)$ close to one solving
$$ wL'(vw)=2/(1-v). $$
Indeed at $P$ the derivative in $w$ is $2/(1-v)^2$, bounded away
from zero even at $v=0$. Cauchy estimates, the implicit function
theorem and compactness of $[0,b]$ give uniform neighborhoods.
Equivalently solve by Rouché on a small circle about one and use
the integral formula for the unique enclosed root. Then $w(v,P)=1$,
and $w$ commutes with coefficient conjugation.

Define
$$ T(t)=\frac{L(vw e^{it})-L(vw)}a-it,\qquad
 J(L)=\frac{\sqrt m}{2\pi}\int_{-\pi}^{\pi} e^{m T(t)}dt. $$
Here and below $J$ depends on $v,m$. Exact Cauchy extraction gives
$$ [z^m]\exp(pL(z))=(vw)^{-m}e^{pL(vw)} J(L)/\sqrt m. \tag{1} $$
This holds also when $vw$ is nonreal. At $v=0$ the fraction in
$T$ is interpreted by continuity. We have $T(0)=T'(0)=0$ and
for $P$,
$$ \Re T_0(t)=-\frac{1-v}{2v}\log\left(1+
                     \frac{2v(1-\cos t)}{(1-v)^2}\right)
               \le -c_b t^2 $$
for some $c_b>0$ by compactness or $\log(1+x)\ge x/(1+x)$.
The second derivatives of $T$ approach those of $T_0$ uniformly
as $L\to P$ by Cauchy estimates, since each angular derivative
has a factor $v$. Thus after shrinking the neighborhood we retain
$\Re T(t)\le-c_b t^2/2$. The Gaussian integral gives a uniform
upper bound for $|J|$.

The real value $J(P)$ is bounded away from zero uniformly. In
fact (1) gives
$$ J(P)=\sqrt m(1-v){2p+m\choose m}
                         v^m(1-v)^{2p}
       \asymp\sqrt{1-v} $$
by the ordinary two-sided Stirling estimates for the factorials.
The implicit constants are absolute. In particular, on a smaller
uniform complex ball about $P$, $J$ stays away from zero by the
one-variable Cauchy derivative bound along lines.

## Uniform control of the prefactor

The analytic functions $w$ and $\log(J(L)/J(P))$ are uniformly
bounded on the smaller ball (shrink to $|J/J(P)-1|<1/2$). Both
commute with coefficient conjugation, for the integral by changing
$t$ to $-t$. For any such functional $f$,
$$ |f(L)-f(P)|=O(\sqrt e),\qquad
      \Re(f(L)-f(P))=O(e). $$
Indeed by (3) of star_growth.md, $L=P+U+iV$ with $U=O(e)$,
$V=O(\sqrt e)$ and real Taylor coefficients for both. Expand first
in $iV$ at $P+U$. Its linear term is purely imaginary and its
quadratic remainder is $O(e)$ by the uniform ball bound. The
change from $P$ to $P+U$ is $O(e)$. In particular
$$ |w|=1+O(e),\qquad \log |J(L)/J(P)|\le K e. \tag{2} $$
The constants are independent of $m,p$. Merely bounding the
distance $L-P$ by $O(\sqrt e)$ would not suffice here.

## The radial exponential term

Put $r=v|w|$. Since $vP'(v)=a$, Taylor expansion in $|w|$ gives
$$ P(r)-P(v)-a\log|w|=O(v e^2). $$
Indeed the linear terms cancel and both second derivatives in
$|w|$ are $O(v)$ in the chosen neighborhoods. By strict growth
from star_growth.md,
$$ \Re L(vw)-P(v)-a\log |w|\le -c e r+O(v e^2)
                               \le -c e v/2 $$
for $0<e\le e_0$ with some fixed $e_0>0$. Combining (1),(2) and
$pv=m(1-v)/2$ bounds the log of the modulus ratio to the Koebe
coefficient by
$$ -c(1-b)me/4+Ke. $$
It is strictly negative for sufficiently large $m$.

For $e\ge e_0$, use Cauchy directly on radius $v$ and strict
growth. The ratio is at most
$\sqrt m\exp(-cpv e_0)/J(P)$, again strictly below one for
large $m$ uniformly. This proves the claim for all large excess
orders independently of how small $m/p$ is.

## Bounded excess orders

At fixed $m$, expand the normalized coefficient
$[z^m]\exp(pL)/( (2p)^m/m! )$. The leading term is $s^m$ and
the remaining terms are a finite polynomial in $1/p$ without
constant term, with coefficients polynomial in $L_1,\ldots,L_m$.
These inputs are bounded uniformly. For example the bound
$|L-P|\le2\sqrt e$ on radius $1/4$ from star_growth.md suffices.
The squared modulus therefore differs from the corresponding
Koebe value by
$$ s^{2m}-1+O_m(e/p). $$
Indeed the difference in every lower power of $p$ is $O_m(e)$
before dividing by $p$ or a higher power, by (1),(3) of that
note or the elementary expansion into real and imaginary parts
(the total number of imaginary factors is even). Since
$1-s^{2m}\ge e$, this is strictly negative for large $p$.
Only finitely many $m$ need this step. This finishes the proof.

By the local transfer in tilted_laplacian.md, for each sufficiently
large $p$ the entire stated range also holds for functions vanishing
at zero with all $p$ zeros in a sufficiently small disk around zero.
Take the minimum radius over the finitely many rows. This does not
control the cluster radius uniformly in $p$, and leaves the full
coefficient problem open.

Run python3 -B star_saddle.py for auxiliary exact checks of the
normalization and fixed-row polynomial argument. The analytic
theorem has not been formalized. No numerical value of $p_0$ is
claimed.
