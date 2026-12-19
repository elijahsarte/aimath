# Every row for a zero of order p−1 at large valence

OpenAI Codex. **Informal theorem, pending independent audit.**
There exists an absolute threshold such that for every integer
$p$ above it and every analytic at most $p$-valent disk function
$F=\sum b_j z^j$ vanishing to order at least $p-1$ at zero,
$$ |b_{p+m}|\le {2p+m-1\choose m} (|b_p|+\lambda |b_{p-1}|),
 \qquad \lambda=\frac{2(p-1)m(2p+m)}{(m+1)(2p+m-1)} $$
simultaneously for every $m\ge1$. No further zero condition.
The proof depends on the informal angular results in star_all.md,
star_annulus.md, star_clusters.md and star_outer.md. The small
valences and lower vanishing orders remain open.

## Reduction to one small root

Otherwise take strict failures with $p\to\infty$, dilating the inputs
slightly so each extends past the circle and still fails. By
star_all.md and star_outer.md it suffices to consider exact order
$p-1$ and one additional root $\alpha$ with $0<|\alpha|<100/p$.
Rotate and scale as in tilted_zero.md:
$$ F=z^p B H^{-2p},\qquad B=D_0-\alpha/z-\bar\alpha z,
 \qquad D_0=1+|\alpha|^2,\quad H(0)=1,\ H'(0)=-s\le0. $$
Write $t=2p\alpha=x+iy$, $\theta=|\Im\alpha|$,
$L=-2\log H$, $P=-2\log(1-z)$, $e=1-s$,
$W=H-(1-z)$, $E=\sum(2n-1)|W_n|^2$ over $n\ge1$,
and $\eta=|e|+E$. All these scalars stay bounded. Put $v=m/(2p+m)$,
$N_m={2p+m-1\choose m}$, $\mu=\lambda/(2p)$,
$u=D_0-st$ and $Z=u+\mu t$. The normalized right side is
$R=|u|+\mu|t|$. In particular
$$ R\ge |Z|+c y^2 \tag{1} $$
for an absolute $c>0$. Indeed the determinant of $u,\mu t$ as
real vectors equals $D_0\mu y$. Rationalize the triangle deficit
twice, using the bounded lengths and $\inf\mu>0$ for large $p$.

The estimates (1) in star_clusters.md apply with absolute constants:
$$ e\ge c\eta-C\theta^2,\qquad
 L-P=U+iV,\quad U=-2ez+O((\eta+\theta^2)|z|^2),\quad
 V=O(\sqrt E|z|^2). \tag{2} $$
Here $U,V$ have real coefficients and the expansion holds on an
absolute small disk, including angular derivatives through order
two. For uniformity in that argument note the Blaschke speed
divided by $p$ is at most $1+3|\alpha|/p$, giving the same bounded
energy and $|H|\le4$ as in tilted_zero.md once $p$ is large.
The even Laurent factor as a function of $X=2-z-z^{-1}$ is
$D(X)=D_0+(X-2)\Re\alpha$. Its difference from one on $[0,20]$
and its derivatives there are $O(1/p)$. In the implicit equation
$Bk^p=D(qk)$, $q=|H|^2$, use the variable $h=p\log k$ and solve
$h=\log D(q e^{h/p})-\log B$. The right side has derivative in
$h$ of size $O(p^{-2})$ on $|h|\le1$ and bounded first two
derivatives in all variables, with each derivative involving $q$
of size $O(1/p)$. Use $1/2<B<2$ in a neighborhood of one.
The extensions of the odd part and its gradient cost $O(\theta)$.
Thus the matched radial weight and trace estimates of
star_clusters.md are uniform. The testing polynomials and their
geometric coefficient bounds there are independent of $p$.

Denote $M=b_{p+m}/N_m$ and let $M_*$ be the same expression for
$H=1-z$. With $A=N_{m+1}/(2pN_m)$, $J=N_{m-1}/(2pN_m)$ we have
$$ A+J=1-\mu,\qquad
 M_*=D_0-At-J\bar t=Z-et+2iJy. \tag{3} $$

## Bounded m

Pass to fixed $m$, and convergent scalars $s,t$. By (2) the
limiting $s$ is in $[0,1]$. The limit of $M$ is
$s^m(1-st/(m+1))$ by the same finite expansion as in star_outer.md.
Its modulus is at most $s^m(|1-st|+m)/(m+1)$. Subtracting from
$|1-st|+m|t|/(m+1)$ gives at least $m(1-s^m)/(m+1)$ because
$|1-st|+|t|\ge1$. Thus $s\to1$, and equality in that triangle
forces the limit of $t$ into $[0,1]$. Now $\eta\to0$ by (2),
$y\to0$, and $Z$ approaches a positive number at least $1/2$.

For the needed error use
$$ M=M_*+(s^m-1)-t(s^{m+1}-1)/(m+1)+G. $$
Then
$$ |\Re G|\le C_m(\eta+\theta^2+|y|\sqrt E)/p,\qquad
 |\Im G|\le C_m(\sqrt\eta+\theta^2)/p. $$
Indeed each $[z^j]e^{pL}/N_j$ for $j=m-1,m,m+1$ is $s^j$
plus $1/p$ times a polynomial in finitely many $L_k$ with real
bounded coefficients depending on $p,m$. Subtract its value at
$P$ and apply (2), noting that imaginary perturbations enter
the real part at least quadratically. The multipliers $A$ and
$D_0$ differ from $1/(m+1)$ and one by $O_m(1/p)$, and
$J=O_m(1/p^2)$.

At $s=1$ the derivative in $s$ of
$-(1-s)t+(s^m-1)-t(s^{m+1}-1)/(m+1)$ is exactly $m$.
Consequently, since $\Im Z=O(y)$, expanding the modulus about $Z$
using (3) gives
$$ |M|\le|Z|-m e+o(\eta+y^2). $$
For example the linear error from $\Im G$ is
$O_m(|y|(\sqrt\eta+\theta^2)/p)$ and the quadratic error is
$O_m(\eta^2+(\eta+y^2)/p^2)$. This contradicts (1),(2).
If $\eta+y^2=0$ the exact formula already gives $M=Z$.

## Diverging m with v bounded below

Pass to $v\ge v_0>0$. Use the construction of star_clusters.md
on the annulus with fixed inner radius $a\ll v_0$. For clarity,
$L$ there becomes $L+p^{-1}\log B$ here and the reference is
$$ P_0=P+p^{-1}\log(D/d)+K_a\theta^2 z,\qquad
 d=\exp([z^0]\log D)=1+O_a(\theta^2). $$
The bottom arc gap, propagation and bound $\delta\ge c_a\eta$
there are uniform by (2). All needed Laurent derivatives on the
fixed annulus cost $O_a(1/p)$ before dividing by $p$. The real
coefficient discrepancy of $\log B-\log D$ costs $O_a(\theta^2)$
and its imaginary part $O_a(\theta)$. In particular
$p\|P_0-P\|_\infty=o(1)$ on $v_0/2\le|z|\le2$.

The conclusion of star_annulus.md still holds for $v\ge v_0$
with constants depending on $v_0$. In its positive-kernel proof
replace $2^n$ by $v_0^{-n}$, $3^n$ by $(2/v_0)^n$ and the pure
kernel lower bound by $c(v_0)(1-v)h_1$. The inner and outer
correction sums are absorbed by taking $a$ small depending on
$v_0$. The scaled angular majorant now has the lower comparison
$\tfrac12\log(1+4 v_0 t'^2/\pi^2)$ at scaled angle $t'$, by
$\sin x\ge2x/\pi$ on $[0,\pi/2]$ and the uniformly vanishing
correction with two derivatives. All remaining Gaussian and tail
estimates are unchanged up to constants.

Thus, by Cauchy comparison against the absolute model integral,
$$ |M|\le e^{-c_a p\eta}(D_0-(1-\mu)x+O_a(p\theta^2)). $$
The reference has used the real even part in (3). Since
$1-\mu=O_{v_0}(1/p)$, its normalized coefficient tends to one.
One must also account for the initial coefficients if $\eta$
is large. In all cases
$R\ge D_0\min(1,\mu/s)$ with value $D_0$ when $s=0$.
This tends to one since $s\le1+O(\theta^2)$.
Failure therefore forces $p\eta\to0$. Now
$D_0-(1-\mu)x=\Re Z-ex$ and $|ex|\le200\eta$.
The strict gap of size $c'_a p\eta$ and (1) absorb this and
$O_a(p\theta^2)=O_a(y^2/p)$, a contradiction.

## Diverging m with v tending to zero

This range needs no annulus estimate. On $z=v e^{i\phi}$ put
$$ T(\phi)=e^{p(P(z)-P(v))-im\phi},\quad
 I=\int T,\quad G(\phi)=p[(L-P)(z)-(L-P)(v)] $$
with normalized angular measure. Then $I\asymp m^{-1/2}$
by Stirling and $|T|\le e^{-c m\phi^2}$ on $[-\pi,\pi]$.
Since $pv=m(1-v)/2$, (2) implies
$$ pU(v)\le -c m\eta+C m\theta^2,\qquad
 |G|\le C m(\eta+v\sqrt\eta+v\theta^2)|\phi|. $$
For large $\eta$ first use directly
$\Re L(z)\le 2sv+O(v^2)$, $P(v)\ge2v$.
The Cauchy quotient bound is
$C\sqrt m\exp(-cm\eta+O(mv+m\theta^2))$ since $B$ is bounded
on this circle. Again $R\ge1-o(1)$, so failure implies
$\eta\to0$. For small $\eta$ use the displayed bound for
$G$ and complete the square, giving
$$ |T|e^{|G|}\le C\exp(-c' m\phi^2+
            C'm(\eta^2+v^2\eta+v^2\theta^4)). $$
This and the negative term in $pU(v)$ force $m\eta=O(1)$.
Here $m\theta^2=O(my^2/p^2)=o(y^2)$.

Exact extraction after removing the phase at $v$ gives
$$ |M|=e^{pU(v)}\left|I^{-1}\int T B e^G\right|. $$
The constant term in the expansion in $G$ inside the modulus is
$M_*$. The remainder after degree one costs
$O(m(\eta^2+v^2\eta+v^2\theta^4))=o(m\eta+y^2)$ by the
last Gaussian bound. The linear term from $U$ costs
$O(\sqrt m(\eta+v\theta^2))=o(m\eta+y^2)$. The term from
$iV$ against $D$ is purely imaginary by conjugation and costs
$O(v\sqrt{m\eta})$. Against $B-D$ it costs only
$O(v\sqrt{m\eta}|y|/m)=o(m\eta+y^2)$ since
$|B-D|\le 2\theta/v$. As $M_*\to1$ and
$|\Im M_*|=O(|y|/m)$ by (3), the purely imaginary term changes
the modulus by $o(m\eta+y^2)$ as well.

Finally $|M_*|\le|Z|+O(\eta)+o(y^2)$ by (3) and
$|\Im Z|=O(|y|)$. Since $m\eta$ is bounded and $|Z|\to1$,
the exponential contributes a saving at least $c''m\eta$
up to $o(y^2)$. This contradicts (1) as before.

These subsequences exhaust every possible failure sequence. Run
`nice python3 -B star_one.py` for exact normalization, determinant
and fixed-row derivative checks. No effective threshold, Lean
verification or unrestricted Goodman proof is claimed.
