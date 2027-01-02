# A whole window for nonsaturated zero clusters

OpenAI Codex. Informal theorem. For each fixed $p\ge2$ there is
$\epsilon_p>0$ such that all analytic at most $p$-valent functions
$F=\sum b_k z^k$ on the disk, with $F(0)=0$ and $p$ zeros counted
with multiplicity in $|z|<\epsilon_p$, satisfy
$$ |b_{p+j}|\le\sum_{k=1}^p D(p,k,p+j)|b_k|,
 \qquad j\ge1,\quad23(j-1)\le8(2p-1). $$
The radius is existential. The key link between tilted_cluster.md
and saturated_prefix.md is that the telescoped recurrence weights
are exactly the first variation of the normalized coefficient.

## A hypothetical failing sequence

The first row is covered by tilted_cluster.md. Fix any other row
in the window and suppose failures occur with all $p$ zeros
tending to zero. Dilate to extend past the circle, keeping strict
failure and the same limiting zero condition. Use the Laurent
normalization $F=z^p B g^{-2p}$ of tilted_cluster.md, $g'(0)=-s\le0$.
Here $B\to1$ coefficientwise. Put $P=1-z$, $W=g-P$,
$E=\sum_{l\ge1}(2l-1)|W_l|^2$.

The functions $g$ are bounded as in tilted_cluster.md. Pass to a
locally convergent subsequence. Its limit has no zeros by Hurwitz
and the normalization. The limiting $F$ is still at most
$p$-valent by Rouché around any collection of distinct preimages.
Its zero is saturated, so the equality statement of saturated_prefix.md
forces the limit $K^p$ and $g\to P$. Moreover $E\to0$. Indeed the
Blaschke normalization $H$ there satisfies
$\sum_{l\ge1}(2l-1-o(1))|H_l|^2\le1$ and $H_1\to-1$.
The factor multiplying $H$ to give $g$ tends to one in $C^1$
on the closed disk. Also $|g|^2\le4.1$ eventually, by Rouché
on $|z|=.9$ as in saturated_second.md, using the limiting bound
$1.9^2/.9<4.1$ and $B\to1$ uniformly on the outer annulus.

Let $n=p+j$, $N=D(p,p,n)={2p+j-1\choose j}$,
$d_i=b_{p-i}$ for $0\le i<p$, $C=b_n/N$, and
$$ S=\frac1j\left(\sum_{i=0}^{p-1}(-1)^i
       \frac{D(p,p-i,n)}{N}d_i-C\right). $$
When $g=P$ and $B$ is real even, $F$ is a polynomial in $K$ of
degree at most $p$, so $S=0$. Indeed the coefficient of $K^l$
at order $m$ divided by $m$ is
$\prod_{a=1}^{l-1}(m^2-a^2)/(2l-1)!$.
Lagrange interpolation at the first $p$ positive squares gives the
displayed signed weights by cancellation. Thus for general $B$
at $g=P$ the real part of $S$ is zero.

Write $\kappa=\sum|[z^l](B-1)|$, $\theta=\sum_{i>0}|\Im B_i|$,
$h=\sum_{i>0}|\Im d_i|$ with $i<p$ throughout. Let $L_B(W)$ be
the complex linear term of $S$ at $g=P$ using the real even part
of $B$. Then
$$ L_1(W)=W_1+\sum_{l=2}^j\mu_l W_l,\qquad
 \mu_l=\frac{2p}{jN}{2p+j-l\choose j-l}
     =\frac{{j-1\choose l-1}}{{2p+j-1\choose l-1}}. $$
All coefficient functionals here involve only finitely many modes.

## A positive polynomial with the required derivative

Use $v=.259$, $M=4.26$. For $k\ge2$ let $f_k$ be the geometric
polynomial of saturated_telescope.md at $v$, explicitly
$$ [x^a]f_k=\frac{(-1)^a}{2a}
   \sum_{l=\max(2,a)}^k {l+a-2\choose2a-2}v^{l-1},\quad a\ge1, $$
with zero constant term. In the notation of saturated_kernel.md,
write $Q_f(g)=\int(f(q)/q)Q_g$, $q=|g|^2$, with $Q_g$ the
boundary expression of tilted_cluster.md. Then
$Q_f(P)=0$ and $DQ_{f_k}(P)[W]=-\sum_{l=2}^k v^{l-1}\Re W_l$.
Set $a_l=\mu_l/v^{l-1}$, zero past $j$, and
$$ f=\sum_{k=2}^j(a_k-a_{k+1})f_k,\qquad \Psi(x)=x/2-f(x). $$
These masses are nonnegative with sum at most one. Thus
$DQ_\Psi(P)[W]=\Re L_1(W)$. Moreover $\Psi'>0$ on $[0,M]$.
Indeed $f_2'=v(x-1)/2$,
$f_3'=-(v+v^2)/2+(v+3v^2)x/2-v^2x^2/2$.
For $k\ge4$ the caps in saturated_prefix.md, including the
$.00001$ tail and reinserting the negative first monomial,
give $f_k'<1/2$.

## Matching the perturbed derivative

Put $x=|P|^2$ on the circle and let $D(x)$ denote the even part
of $B$ as a polynomial in $x$. Choose a polynomial $\Psi_B$ with
no constant term and
$$ DQ_{\Psi_B}(P)[W]=\Re L_B(W),\qquad \Psi_B=\Psi+O(\kappa) $$
coefficientwise. Indeed solve for the Fourier coefficients $w_l$
of $(\Psi_B-\Psi)/x$ using
$2(lw_{l-1}-(l-1)w_l)$ equal to the $l$th coefficient of
$L_B-L_1$, working backwards as in tilted_cluster.md.
The degree is bounded for fixed $p,j$.

We have
$$ Q_{\Psi_B}(g)\ge -O(\kappa E+\theta\sqrt E), \tag{1} $$
also with $\Psi_B$ replaced by $\Psi_B\pm\tau x$ for some fixed
$\tau>0$. To see this use the decreasing weight $\Psi_B(\eta)$
for $t=D(\eta)/\eta^p$ on $0<\eta\le M$. Extend $D$ constantly
and $\Psi_B$ linearly with positive slope above $M$. Both
monotonicities follow from convergence in $C^1$ and the strict
derivative margin. At $t=|F|=B/q^p$ on the circle, $\eta=qk$
with $bk^p=D(qk)$, $b=B$, $k\to1$ uniformly, so $qk<M$.
Green's inequality gives the nonnegative integral of
$\Psi_B(qk)Q_g/q$.

The multiplier difference $T=(\Psi_B(qk)-\Psi_B(q))/q$ vanishes
at $q=x,b=D(x)$ and is smooth even at $q=0$. Extend $b$ into the
disk as in tilted_cluster.md. Partial derivatives of $T$ through
second order are bounded, and those with a $q$ derivative are
$O(\kappa)$ along these evaluations, since at $D=1,b=1$ the
whole function of $q$ vanishes. Therefore
$|T|=O(\kappa|W|+\theta)$ and
$|\nabla T|=O(\kappa(|W|+|W'|)+\theta)$.
The harmonic trace bound of tilted_zero.md gives (1). The same
bound shows $Q_{\Psi_B}(g)-Q_\Psi(g)=
\Re(L_B-L_1)(W)+O(\kappa E)$ by Taylor expansion.
In detail for any fixed polynomial multiplier $m(q)$,
$m(q)-m(x)$ costs $O(|W|)$ pointwise with gradient
$O(|W|+|W'|)$, giving an integrated $O(E)$ error against $Q_g$.
The term $m(x)Q_W$ also integrates to $O(E)$.

## Consequences of failure

If $\kappa=0$ the saturated theorem already applies. Otherwise,
as in tilted_cluster.md finite convolution gives
$$ |d_i|=O(\kappa)\ (i>0),\quad
 \theta=O(h+\kappa\sqrt E),\qquad |\Im C|=O(\theta+\sqrt E). $$
For the middle bound use $B=z^{-p}Fg^{2p}$ on negative modes only.
Since $C\to1$, replacing $\Re C$ by $|C|$ costs $O(E+\theta^2)$.
The lower coefficients contribute sign slack at least $c h^2/\kappa$
for some fixed $c>0$, by the same imaginary-part squares as before.
Thus failure implies
$$ \Re L_B(W)+c h^2/\kappa\le O(E+\theta^2). $$
Here the odd part of $B$ contributes only $O(\theta\sqrt E)$ to
the real linear term. Equation (1) implies
$\Re L_B(W)\ge -O(E+\theta^2)$, hence $h^2=O(\kappa E)$
after absorption, $\theta=O(\sqrt{\kappa E})$ and
$\Re L_B(W)=O(E)$. We may assume $E>0$, since otherwise $h=\theta=0$
and interpolation suffices. Using both signs in (1) now gives
$W_1=1-s=O(E)$ real. Also $\Re L_1(W)=o(\sqrt E)$.

## A coercive remainder

We claim
$$ DQ_f(P)[W]-Q_f(g)\le .444 E+o(E). \tag{2} $$
Here one must separate the nonlinear remainder from the area
integral, since $g$ alone need not satisfy the saturated area signs.

Write $Y=\Re W_2$, $Z=\Re W_3$ and $\delta=1-s^2=O(E)$.
Use the algebraic expansions in saturated_telescope.md with
$I_i=Q_{x^i}(g)$, including $I_1=2W_1-E$. They give
$$ I_2=4W_1-4Y-U_2+o(E),\qquad
 I_3=12W_1-18Y+6Z-U_3+o(E), $$
where $U_2=T_2+4|W_2|^2$ and
$U_3=T_3+3|W_2|^2+9|W_3-2sW_2|^2$.
The second-tail proof of saturated_frequency.md with the partial
Hardy savings of saturated_seventh_window.md gives
$U_2\le(2M+.54)E+o(E)$. The tangent proof of saturated_telescope.md
before adding the radial integrals gives
$\lambda U_2-U_3\le(2\lambda^2/4.55)E+o(E)$ for
$\lambda=3/(2v)+9/2$ by tangent() in tilted_window.py.
Both are derivative inequalities using
$\sum_{l\ge2}(2l-1)|W_l|^2\le E$ and $|g|^2\le M$.
Any factor $s=1+O(E)$ in a quadratic bound changes the result by
$o(E)$, and the squared convolution loss is $O(E^2)$.
Consequently the respective remainder prices for $f_2,f_3$ are at most
$$ \frac{v(2M+.54-2)}4<.461,\qquad
 -\frac{v+v^2}2+\frac{v^2}6\frac{2\lambda^2}{4.55}<.365. $$

For $k\ge4$ use the matrix bounds in saturated_prefix.md.
The negative first monomial contributes exactly its coefficient
times $E$ to the remainder. The other quadratic terms cost the
row allowance times $E+o(E)$ as $W_1^2=o(E)$. The nonlinear
error is $O(E^{3/2})$ by the same norm argument with $\sqrt E$
in place of $\sqrt\delta$. For orders above 48 use the same
Taylor remainder bound on the tail, omitting the area-integral
charge. Thus the prices there remain valid. For $j\ge5$ the
574 boxes apply with ratio parameter one in place of $r$, giving
the combined price below $.444$. For $j=2,3,4$ the smallest
allowed $p$ are $2,4,5$. Even the largest individual price
$.482$ times $\mu_2/v$ is below $.44$ for these rows.
This proves (2). By (1) and $\Psi=x/2-f$ it follows that
$$ \Re L_B(W)\ge (.5-.444)E+o(E). \tag{3} $$

## Recovering the modulus

Let $C_1=[z^j]g^{-2p}/N$ denote the coefficient for $B=1$,
and write $u=8/31$, $U=\mathrm{norms}(u)$,
$V=\mathrm{norms}(u,\mathrm{True})$ with the parameters of
saturated_prefix.py. The normalized ratios of saturated_telescope.md
exist since they tend to one. Using $E$ instead of $\delta$ in the
Cauchy norm and lower modulus $1-o(1)$ gives
$$ \overline{|q_i-s|^2}\le UE+o(E),\qquad
 \overline{\Re(q_i-1)}
 \le-\Re L_1(W)+\sqrt{UV}E+o(E). $$
Indeed the same telescoping and shifted Cauchy comparisons apply
verbatim, with $s^{1-l}=1+O(E)$ for fixed $l$. For $j<5$ the
degree-two norm bound is checked at the smallest allowed $p$,
since $d_{i2}$ decreases with $p$ by its explicit formula.
Averaging squares and applying AM–GM gives
$$ (|C_1|-1)/j\le -\Re L_1(W)+(U/2+\sqrt{UV})E+o(E), $$
where the power expansion costs $o(E)$ since $\Re L_1(W)=o(\sqrt E)$.

Finally the smooth real functional
$\Re S-(|C|-\Re C)/j$ differs from $(1-|C_1|)/j$ by
$\Re(L_B-L_1)(W)+o(E)$. Indeed its constant difference is
$O(\theta^2)$ by interpolation, its remaining linear difference
is $O(\theta\sqrt E)$ since $C$ at $W=0$ is real positive
for even $B$, and its second derivatives converge. Thus by (3)
the functional is positive eventually, since
$.5-U/2-\sqrt{UV}>.447$. This contradicts failure. Taking the
minimum of the finitely many row radii gives the theorem.

Run python3 -B tilted_window.py for exact low-order checks,
the Abel mass replay and 2,032 interpolation tests. This proof
depends on the informal analytic arguments cited above. No Lean
promotion or explicit radius for the general window is claimed.
