# All saturated rows at sufficiently large valence

OpenAI Codex. **Informal theorem, pending independent audit.**
There exists an absolute $p_0$ such that for every integer $p\ge p_0$
and every analytic at most $p$-valent function $F=z^p+O(z^{p+1})$
on the disk,
$$ |[z^{p+m}]F|\le {2p+m-1\choose m}\quad\text{for every }m\ge1. $$
Equality in any row occurs only at rotated Koebe powers. The
unrestricted Goodman problem also includes nonsaturated functions
and small valences. Neither is disposed of by this argument.

The key point is uniformity even when the saddle tends to the
boundary arbitrarily fast. All constants below are absolute.
By star_saddle.md with $C=2$ it suffices to treat $m\ge2p$.
Use the notation of star_growth.md, now allowing rotation by any
angle. Put
$$ v=\frac m{2p+m}\ge\tfrac12,\qquad q=1-v,\qquad
 z(t)=v e^{iqt},\quad |t|\le\pi/q. $$
Rotate to maximize $\Re L$ on this circle at $v$. Write
$$ \delta=P(v)-\Re L(v),\quad
 k(t)=P(v)-\Re P(z(t)),\quad
 f(t)=P(v)-\Re L(z(t)). $$
This $\delta$ is a height deficit, distinct from coefficient deficits
in earlier notes. We have $f\ge\delta\ge0$, and $\delta=0$ forces
Koebe by strict growth after returning to the coefficient rotation.
Also
$$ \log(1+t^2/5)\le k(t)
 =\log(1+4v\sin^2(qt/2)/q^2)\le\log(1+t^2). \tag{1} $$
The star comparison applied to exponentials gives for all $h>0$
$$ \int e^{-h f}\,dt\le\int e^{-h k}\,dt. \tag{2} $$
Indeed the top integrals imply the comparison for positive parts
above any horizontal threshold by maximizing the excess over all
arc measures. Integrate against the second derivative of the
exponential. All integrals below use the full scaled circle unless
restricted.

## Positive harmonic control at an angular center

For a real angle $u$ let $L^*(z)=\overline{L(\bar z)}$ and set
$$ A_u(z)=P(z)-\tfrac12(L(e^{iu}z)+L^*(e^{-iu}z)),\qquad
 T_u(z)=\int_0^z A_u(\xi)\,d\xi/\xi. $$
Both have real coefficients. By star comparison
$\Im T_u(r e^{ix})\ge0$ for $0\le x\le\pi$. It equals the
half integral of $\Re(P-L(e^{iu}\cdot))$ on the centered arc.
Consequently for a finite positive measure $\nu_u$ on $[-1,1]$,
$$ T_u(z)=\int\frac{z}{1-2xz+z^2}\,d\nu_u(x),\qquad
 A_u(z)=\int\frac{z(1-z^2)}{(1-2xz+z^2)^2}\,d\nu_u(x). \tag{3} $$
To verify this directly, push
$(2/\pi)\Im T_u(r e^{ix})\sin x\,dx$ on $[0,\pi]$ forward by
cosine. The mass is $r[z]T_u$. Against the polynomial
$\sin(nx)/\sin x$ in $\cos x$, the integral is $r^n[z^n]T_u$
by orthogonality. Take a weak subsequential limit as $r\uparrow1$
and sum the geometric sine series. Differentiate for the second
identity. In particular $A_u(v)=f(u/q)$ with periodic interpretation.

Writing $X=1+|t|$, for $0\le j\le3$ one has
$$ |\partial_t^j A_u(z(t))|\le C_j X^5 A_u(v). \tag{4} $$
For the values compare the kernel at $z(t)$ with its positive
value at $v$. Each denominator factor $1-e^{\pm i\phi}z(t)$
has modulus at least $q$ and changes from the value at $v$ by at
most $q|t|$. The numerator factor $1-z^2$ costs at most $1+2|t|$
relative to its initial value. The same comparison holds up to
absolute constants for complex increments of $t$ of modulus $1/8$,
since $ve^{q/8}\le1-q/2$. Use the Cauchy estimates there.
Likewise each of the first three positive-order derivatives of
$P(z(t))$ is absolutely bounded.

Set $B=(L-L^*)/(2i)$ and $b(t)=B(z(t))-B(v)$. We claim for
$0<\delta\le1$ that
$$ |b(t)|\le C\sqrt\delta\, t^2 X^5. \tag{5} $$
Indeed
$$ f(y)+f(-y)=2k(y)+2\Re A_0(z(y)), $$
so by positivity and (4), $A_u(v)=O(\delta)$ for
$|u|\le q\sqrt\delta$. The identity
$\partial_u^2 A_u(z(t))=q^{-2}\partial_t^2(A_u(z(t))-P(z(t)))$
gives a bound $O(X^5/q^2)$ also after one further $t$ derivative.
A first difference in $u$ of step $q\sqrt\delta$ with Taylor
remainder therefore bounds $\partial_t\partial_u A_u(z(t))|_{u=0}$
by $O(X^5\sqrt\delta/q)$. Since
$\partial_u A_u|_{u=0}=zB'(z)$, this bounds $|b''(t)|$ by
$C X^5\sqrt\delta$. Also $b'(0)=0$ by the maximizing rotation.
Twice integrating proves (5).

## Local comparison and exclusion of remote peaks

Put $a(t)=A_0(z(t))-\delta$,
$D(t)=-a(t)+i b(t)$. Then
$$ L(z(t))-i\Im L(v)=P(z(t))-\delta+D(t). $$
The estimates above and the purely imaginary $a'(0)$ give
$$ |a(t)|\le C\delta |t| X^5,\quad
 |\Re a(t)|\le C\delta t^2 X^5,\quad
 |D(t)|\le C\sqrt\delta X^7. $$
Use the central interval $I=\{|t|\le\delta^{-1/32}\}$ clipped
to the scaled circle. For sufficiently small $\delta$,
$$ |\Re D(t)|\le k(t)/2\qquad(t\in I). \tag{6} $$
For $|t|\le1$ use the quadratic vanishing of both real terms,
and above one use $\sqrt\delta X^7=o(1)$ uniformly on $I$.

Fix $H=64$. On $I$, Taylor expansion of
$e^{-H f}=e^{-H k}e^{H(-\delta+\Re D)}$ gives
$$ \left|\int_I(e^{-H f}-e^{-H k})dt\right|\le C\delta. $$
Indeed $\Re(i b(t))$ is odd and cancels, the other linear terms
are bounded by $C\delta X^7$, and the quadratic remainder after
weighting costs at most $C\delta X^{14} e^{-H k/2}$ by (6).
All integrals converge uniformly by (1). Outside $I$ the model
integral costs $O(\delta^{(2H-1)/32})=O(\delta)$. Hence (2) yields
$$ \int_{I^c}e^{-H f}\,dt\le C\delta. \tag{7} $$

In fact $f\ge1$ outside $I$ once $\delta$ is small. Otherwise
at some $t_0$ there we have $A_{qt_0}(v)<1$. Applying (4) at that
center shows $f(t_0+y)+f(t_0-y)\le C$ throughout $|y|\le1$.
Each term is nonnegative. The boundary of $I$ when nonempty in
the circle has $f\ge k/2\to\infty$ by (1),(6). Thus this whole
interval, interpreted periodically, is outside $I$. This contradicts
(7) since it contributes at least $2e^{-HC}$. The same lower
bound one for $k$ outside $I$ follows directly from (1).

## Compare the exact complex integrals

Write
$$ W(t)=\exp\{p(P(z(t))-P(v))-imqt\},\qquad J=\int W(t)dt. $$
By the binomial coefficient and the Stirling estimate in
star_saddle.md,
$$ J=(2\pi/q){2p+m-1\choose m}v^m q^{2p}\asymp p^{-1/2}. $$
Also for any fixed nonnegative integers $j,l$ and $p$ sufficiently
large,
$$ \int |t|^j X^l e^{-pk/2}\,dt=O_{j,l}(p^{-(j+1)/2}). \tag{8} $$
This follows by Gaussian domination on $|t|\le1$ and factoring
out an exponentially small term on the complement, retaining a
fixed integrable power of $1+t^2/5$.

By (2) with $h=p/2$ and (8), the modulus of the coefficient
divided by its Koebe bound is at most $C e^{-p\delta/2}$. Hence
a non-strict case has $p\delta\le C_0$. We may take $\delta$ as
small as needed by taking $p$ large. The same modulus ratio is
exactly
$$ e^{-p\delta}\left|J^{-1}\int W(t)e^{pD(t)}dt\right|. $$
On $I^c$ the absolute integral inside the modulus before dividing
by $J$ is $O(\delta e^{-(p-H)})$ by (7), the lower bound on $f$
and $p\delta\le C_0$. The omitted model integral satisfies the
same bound.

On $I$ expand through first order. The linear term in $-a$ after
division by $J$ costs $O(\sqrt p\,\delta)$ by (8). The one in
$i b$ is purely imaginary by conjugation symmetry, and costs
$O(\sqrt\delta)$ by (5),(8). The quadratic remainder after
division is at most
$$ C p^{5/2}\int (\delta^2 t^2+\delta t^4) X^{10}e^{-pk/2}dt
       =O(p\delta^2+\delta)=O(\delta) $$
by (6) and (8). Thus the inside modulus is at most
$1+C\sqrt p\,\delta$ since the purely imaginary error enters
quadratically. Multiplication by $e^{-p\delta}$ gives a strict
bound below one for every positive $\delta$ and sufficiently
large $p$. This proves the claimed informal theorem.

Run python3 -B star_all.py for exact checks of the algebraic kernel,
scaling, normalization and exponent choices. This proof has no
effective estimate for $p_0$ and no new Lean verification.
