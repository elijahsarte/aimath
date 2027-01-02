# The first Goodman row with a single small displaced zero

OpenAI Codex. Informal analytic theorem. Let $p\ge2$ and suppose
$F=\sum b_jz^j$ is analytic and at most $p$-valent in the disk,
with a zero of order $p-1$ at zero and another zero $\alpha$ satisfying
$0<|\alpha|\le10^{-6}/p$. Then
$$ |b_{p+1}|\le 2p|b_p|+(p-1)(2p+1)|b_{p-1}|. $$
Equality holds precisely for source rotations and constant nonzero
multiples of
$$ (1-a)^2 K^p-a K^{p-1},\qquad
 K=z/(1-z)^2,\quad a=|\alpha|. $$
These are at most $p$-valent by univalence of $K$ and attain equality
by expansion. The row at $a=0$ is covered separately in gap.md.

The key is to select the radial weight in the signed area test
so its values on the equality curve have just two Fourier modes
after dividing out the squared modulus of the auxiliary function.
A generic power weight leaves unwanted linear terms in high coefficients.

## Normalize

First take $F$ analytic past the closed disk with no boundary zero,
allowing $0<a\le 2\cdot10^{-6}/p$. The two indicated zeros exhaust
all multiplicity by perturbation of the target. Scale the output and
rotate the input to write
$$ F=\frac{z^{p-1}(z-\alpha)(1-\bar\alpha z)}{g^{2p}},
\qquad g=1-sz+\sum_{k\ge2}g_kz^k,\quad s\ge0. $$
Here $g$ is analytic and nonvanishing on the closed disk by taking
a logarithm. The rotation also acts on $\alpha$. Put
$H=g/(1-\bar\alpha z)^{1/p}$ so $F=B/H^{2p}$ for the corresponding
Blaschke product $B$. Its angular speed is at most $p+3a$.
Integrating $|F|^{-1/p}d\arg F$ as in saturated_second.md and
cluster.md gives
$$ 2\sum k|H_k|^2\le(1+3a/p)\sum|H_k|^2,\qquad
 \sum k|H_k|^2<1.001. $$
Hence $s\le1.01$. On $|z|=1/2$ we have $|H|<2$ by Cauchy
since $\sum 4^{-k}/k\le1/3$ for $k\ge1$, and
$|B|\ge2^{-p}(1-2a)/(1+a/2)$. Thus $|F|>10^{-p}$ there.
Every value strictly below this modulus already has $p$ preimages
inside that circle by Rouché. Consequently $|H|^2\le10$ outside
and then throughout by maximum modulus. In particular $|g|\le4$.

## A calibrated radial test

Put $L=(1-a)^2$, $A=1-a+a^2$, $d=a/(2L)$. For $t>0$ take
$\eta>0$ solving $t=(L+a\eta)/\eta^p$. This gives a strictly
decreasing weight $\eta+d\eta^2$ tending to zero at infinity.
Therefore
$$ \int_{\partial\mathbb D}(\eta+d\eta^2)d\arg F\ge0,\qquad
 t=|F|. $$
Indeed subtract the image curve from $p$ copies of a sufficiently
large positive circle. Winding numbers are nonnegative and zero
near the origin. Green's formula with winding numbers gives
the assertion since the radial derivative of the weight is negative.

On the circle $F=z^p b/g^{2p}$ with $b=|1-\bar\alpha z|^2$.
Write $q=|g|^2$ and $k=k(q,b)>0$ for the unique positive solution of
$$ b k^p=L+aqk,\qquad c(q,b)=k-1+dqk^2. $$
Then $\eta=qk$. With normalized circle measure the area test becomes
$$ 0\le\int(1+c(q,b))Q_g,\qquad
 Q_g=|g|^2-2\Re(zg'\bar g). $$
Here the positive real factor $b$ makes no contribution to
the angular derivative. For $P=1-z$, $x=|P|^2$, $b_0=L+ax$,
we have $c(x,b_0)=dx$ exactly.

## Controlling the nonlinear error

Set $W=g-P$, $E=\sum_{j\ge1}j|W_j|^2$,
$\theta=|\alpha-a|$ and $T=c(q,b)-dx$. Extend $b$ to the disk
by $b=b_0-2\Re((\bar\alpha-a)z)$. It lies between $.99$ and $1.01$.
For $q\in[0,16]$, $.99\le b\le1.01$, the equation for $k$ gives
$.9<k<1.1$, $k^p<1.1$ and
$pbk^{p-1}-aq=pL/k+(p-1)aq>.85p$.
Implicit differentiation yields
$$ |k_q|\le2a/p,\quad |k_b|\le2/p,\quad
 |k_{bq}|\le12a/p,\quad |k_{bb}|\le14/p. $$
Indeed the second derivative of $bk^p-L-aqk$ in $k$ costs at most
$1.4p^2$ and the mixed derivative in $b,k$ at most $1.4p$.
Thus $|c_q|\le5a$, $|c_b|\le4$, $|c_{bq}|\le40a$ and
$|c_{bb}|\le50$.

Use $|q-x|\le6|W|$, $|\nabla(q-x)|\le8|W'|+2|W|$,
$|\nabla b_0|\le4a$. Since $d\le a$, comparing with $c(x,b_0)$
gives
$$ |T|\le30a|W|+8\theta,\qquad
 |\nabla T|\le50a(|W'|+|W|)+10\theta. $$
For the gradient use also $|k_{qq}|\le10a^2/p$ by the same
implicit estimate, hence $|c_{qq}|\le40a^2$. The four terms are
$c_q(q,b)\nabla(q-x)$, $c_b(q,b)\nabla(b-b_0)$ and the differences
of the two partial derivatives times $\nabla x,\nabla b_0$ respectively.

Use normalized disk measure and the Frobenius norm for gradients.
Both disk and boundary norms of $W$ are bounded by $\sqrt E$,
while $\|W'\|_{\rm disk}=\sqrt E$. Thus $\sup|T|\le196a$ and
$$ \|\nabla(T\bar g)\|_{\rm disk}\le800a\sqrt E+60\theta $$
by $g'=-1+W'$. Since $Q_P=0$ on the circle,
$|Q_g+2\Re(zW'\bar g)|\le8|W|$ there. For a smooth function $U$
$$ 2\left|\int_{\partial\mathbb D} zW'U\right|
 \le\sqrt{2E}\,\|\nabla U\|_{\rm disk}. $$
This follows by Fourier Cauchy and the Dirichlet principle,
since the harmonic extension of the trace of $U$ has squared
gradient norm $2\sum |j||U_j|^2$. Apply it to $T\bar g$.

Finally $|\int x Q_W|\le20E$ by the same estimate with $x\bar W$,
using $x\le4$, $|\nabla x|\le4$. Integrating the linear terms
in $xQ_g$ gives $4(1-s)-4\Re g_2$ by $x=2-z-\bar z$.
Together the costs of $TQ_g$ and $dx Q_W$ are bounded by
$2000aE+200\theta\sqrt E$. Since
$\int Q_g=2(1-s)-\sum(2j-1)|W_j|^2$, the area inequality gives
$$ \frac2L(A(1-s)-a\Re g_2)
 \ge(1-2000a)E-200\theta\sqrt E
 \ge .7E-50000\theta^2. $$
In particular $A(1-s)-a\Re g_2\ge .3E-25000\theta^2$.

## Coefficient comparison

Write $c_*=p+1/2$, $\lambda=p-1/2-1/(2p)$,
$A_0=1+a^2$. After dividing by $2p$ the desired inequality is
$$ |C|\le |A_0-2p\alpha s|+\lambda a,\qquad
 C=A_0s-\alpha(c_*s^2-g_2)-\bar\alpha/(2p). $$
If $s\le.8$ this holds strictly by $|g_2|\le4$. Otherwise
$\Re C>1/2$, $|\Im C|\le2p\theta+a|g_2|$, so
$|C|\le\Re C+8p^2\theta^2+2a^2 E$.
Subtracting $\Re C$ from $A_0-2ps\Re\alpha+\lambda a$ gives
$$ A(1-s)-a\Re g_2+ac_*(1-s)^2+
 (a-\Re\alpha)(2ps-c_*s^2-1/(2p))+\Re((a-\alpha)g_2). $$
The parenthesis multiplying $a-\Re\alpha=\theta^2/(2a)$
is at least $p/2$ for $.8\le s\le1.01$. The final term costs at
most $.1E+2.5\theta^2$. Consequently the gap is at least
$$ (.2-2a^2)E+(p/(4a)-25002.5-8p^2)\theta^2, $$
strictly positive unless $g=P$ and $\alpha=a$.

For a general function use $F(\rho z)$ with $\rho\uparrow1$.
The new displaced zero has modulus $a/\rho$ within the doubled
radius. The output scales have finite nonzero limiting modulus
by the coefficient at $p-1$. Pass to a convergent subsequence
of rotations and phases. The normalized auxiliary functions
converge locally by taking the branches equal to one at zero,
or coefficientwise by the defining series identity. Equality
requires $s>.8$ eventually by the uniform strict margin below,
then each finite part of $E$ tends to zero and $\theta\to0$.
This gives exactly the stated family.

Run python3 -B tilted_zero.py for the rational arithmetic budget.
The area and trace arguments are informal. No Lean promotion.
