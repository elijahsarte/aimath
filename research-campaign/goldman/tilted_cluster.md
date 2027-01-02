# A first-row area test for arbitrary small zero clusters

OpenAI Codex. Informal theorem. Let $p\ge2$, $R=10^p$, and
$F=\sum b_kz^k$ be analytic and at most $p$-valent in the disk
with $F(0)=0$. If $F$ has $p$ zeros counted with multiplicity
in $|z|\le R^{-40}/2$, then
$$ |b_{p+1}|\le\sum_{k=1}^p D(p,k,p+1)|b_k|. $$
The zeros can be distinct and have arbitrary arguments. There is
no hypothesis on the logarithmic derivative. The radius is very
small. This extends the calibration in tilted_zero.md to many
displaced zeros at the expense of range.

## A Laurent product and the missing linear terms

As in tilted_zero.md, first suppose $F$ extends past the circle,
allowing $|\alpha_i|\le R^{-40}$ for each zero. By perturbing
the target these exhaust the zeros, including boundary zeros.
Put
$$ B(z)=\prod_{i=1}^p(1-\alpha_i/z)(1-\bar\alpha_i z)
       =\sum_{j=1-p}^{p-1} B_jz^j. $$
There is a zero at zero, so no modes $\pm p$. Scale and rotate to
write $F=z^p B/g^{2p}$ where $g(0)=1,g'(0)=-s\le0$ and $g$ is
analytic and nonvanishing on the closed disk. Write $P=1-z$,
$W=g-P$ and $E=\sum_{j\ge1}j|W_j|^2$.

The estimates of tilted_zero.md apply with
$H=g/\prod_i(1-\bar\alpha_i z)^{1/p}$ using branches equal
to one at zero. Indeed the mean angular speed per zero of the
Blaschke product is pointwise at most $1+3R^{-40}$ and on
radius $1/2$ its modulus exceeds $.45^p$. Thus
$\sum j|H_j|^2\le1.001$, $|g|\le4$, $s\le1.01$.
On $|z|=.1$, Cauchy gives $|H-1|^2\le1.001/99$. The product
multiplying $H$ differs from one by at most $3R^{-40}$ there
by summing logarithms, so $|g-1|<.2$.

Set $d_j=b_{p-j}$ for $0\le j\le p-1$, $C=b_{p+1}/(2p)$,
$\lambda_j=D(p,p-j,p+1)/(2p)$ and
$S=\sum_{j=0}^{p-1}(-1)^j\lambda_jd_j-C$. Factorial cancellation
gives $2p\lambda_j={2p+1\choose j+1}-{2p+1\choose j}$, hence
$$ S=-[z]\,(1-z^2) B(P/g)^{2p}/(2p). $$
Here $[z]$ extracts the first Laurent coefficient. The real part
of the constant-in-$W$ term vanishes since $B_1=\bar B_{-1}$.
The linear term is
$$ [z](1+z)BW=\sum_{j=1}^p(B_{1-j}+B_{-j})W_j. $$
Write $A_j=\Re(B_{1-j}+B_{-j})$ and $\theta=\sum_{j=1}^{p-1}|\Im B_j|$.

For later estimates $\sum |[z^j](B-1)|\le (1+R^{-40})^{2p}-1
\le3pR^{-40}\le R^{-39}$. On $|z|=.1$ we have $|W|\le\sqrt E$
and $|P+tW|\ge.8$ for $0\le t\le1$. Thus the coefficients through
$p$ of $g^{\pm2p}$ have magnitude at most $R^3$, and their
differences from those for $P^{\pm2p}$ at most $R^4\sqrt E$.
These follow by Cauchy, with factor at most $R$, and one
differentiation in $t$. Likewise the coefficients through $p$
of the remainder after linearization of
$(1-z^2)(P/g)^{2p}/(2p)$ cost at most $R^4 E$ by differentiating
twice. Indeed the uniform second derivative is at most
$2(2p+1)(1.1/.8)^{2p}E/.8^2$. This remainder begins at degree
two, so only $B-1$ contributes. Consequently
$$ \Re S\ge\sum A_j\Re W_j-2\theta\sqrt E-R^{-35}E. \tag{1} $$

## Matching a positive radial weight

Let $x=2-z-z^{-1}$ on the circle, and let $D(x)$ be the even
part of $B$, obtained by replacing the coefficients with their
real parts. Solve backwards from $w_p=0$ for real numbers
$$ j w_{j-1}-(j-1)w_j=A_j,\qquad j=p,p-1,\ldots,1. $$
Let $w(x)=w_0+\sum_{j=1}^{p-1}w_j(z^j+z^{-j})$.
Both $D-1$ and $w-1$, including their first two derivatives,
are bounded on $[0,20]$ by $\gamma=R^{-30}$. Indeed each
$w_j$ differs from the solution for $B=1$ by at most $2R^{-39}$
by convex averaging. The polynomials $z^j+z^{-j}$ satisfy
$e_{j+1}=(2-x)e_j-e_{j-1}$, starting at $2,2-x$.
Their coefficient absolute sums weighted by $20^k$ at degree $k$
are at most $2\cdot24^j$ by induction, with a factor at most $p^2$
for either derivative. Even $4p^3\,24^p R^{-39}<\gamma$.

For $t>0$ solve $t=D(\eta)/\eta^p$ and use the weight
$\eta w(\eta)$. Extend both functions constantly above 20.
The first expression strictly decreases onto the positive axis
and the weight increases in $\eta$, vanishing at zero. Green's
formula as in tilted_zero.md thus applies (piecewise smooth
weights suffice). On the circle $t=|F|=B/q^p$ with $q=|g|^2$.
Writing $b=B$ there, define
$$ b k^p=D(qk),\qquad c(q,b)=k w(qk)-1. $$
Then $\eta=qk$ and the normalized area inequality is
$$ 0\le\int(1+c(q,b))Q_g,\qquad
 Q_g=|g|^2-2\Re(zg'\bar g). $$
At $q=x,b=D(x)$ the multiplier $1+c$ is exactly $w(x)$.
As $Q_P=0$, the linearization of the integral with that fixed
multiplier is
$$ 2\Re\int w(x)(W-zW'+W')=2\sum A_j\Re W_j. $$

## Estimating the difference

In the disk write $x=|P|^2$ and extend
$b=D(x)+i\sum_{j\ge1}\Im B_j(z^j-\bar z^j)$.
Thus $|b-D(x)|\le2\theta$ and $|\nabla(b-D(x))|\le 2p\theta$.
Here $|b-1|\le2\gamma$ and $0\le q\le16$, so $.9<k<1.1$ and
$qk<20$. For $G=bk^p-D(qk)$ we have
$G_k>.8p$, $|G_{kk}|\le2p^2$, $|G_b|\le2$, $|G_{bk}|\le2p$,
$|G_q|,|G_{kq}|,|G_{qq}|\le20\gamma$. In particular
$$ |c_b|\le4,\quad |c_{bb}|\le100,\quad
 |c_q|,|c_{bq}|,|c_{qq}|\le100\gamma. $$
For clarity, $|k_b|\le2/p$, $|k_q|\le2\gamma/p$ from
$k^p<1.1$ and $|D'|\le\gamma$. In the second derivative
formula divide
$G_{ij}+G_{ik}k_j+G_{jk}k_i+G_{kk}k_ik_j$ by $-G_k$.
For $i,j=b,q$ the resulting bounds are $20/p$ for $bb$
and $50\gamma/p$ otherwise. Substitution into $k w(qk)-1$
gives the displayed bounds.

As in tilted_zero.md, for $T=c(q,b)-c(x,D(x))$ these imply
$$ |T|\le R^2(\gamma|W|+\theta),\qquad
 |\nabla T|\le R^3(\gamma(|W'|+|W|)+\theta). $$
Indeed $|q-x|\le6|W|$, $|\nabla(q-x)|\le8|W'|+2|W|$,
$|\nabla x|\le4$, and use the second derivatives for the
differences multiplying $\nabla x$ and $D'(x)\nabla x$.
The normalized disk gradient norm of $T\bar g$ is at most
$R^4(\gamma\sqrt E+\theta)$ by the product rule, using
$|g'|\le1+|W'|$ and $\sup|T|\le8R^2\gamma$.
The trace estimate in tilted_zero.md now gives
$$ \left|\int TQ_g\right|
 \le 8R^2(\gamma E+\theta\sqrt E)
        +2R^4(\gamma E+\theta\sqrt E). $$
Also $|\int (w(x)-1)Q_W|\le30\gamma E$ by the same estimate
using $\|\nabla((w(x)-1)\bar W)\|_{\rm disk}
\le(4+\sqrt2)\gamma\sqrt E$. Since $\int Q_W\le-E$, we obtain
$$ 2\sum A_j\Re W_j\ge(1-R^5\gamma)E-R^5\theta\sqrt E. $$
Together with (1) and Young's inequality this gives
$$ \Re S\ge .3 E-R^{13}\theta^2. \tag{2} $$

## The odd modes are paid for by the earlier coefficients

Set $h=\sum_{j=1}^{p-1}|\Im d_j|$. By the bounds for
$g^{\pm2p}$, convolution with $B-1$ gives
$$ |d_0-1|,\ |d_j|\ (1\le j<p),\ |C-s|\le R^{-35}. $$
Moreover
$$ \theta\le R^3 h+R^{-25}\sqrt E,\qquad
 |\Im C|\le R^4\theta+R^{-30}\sqrt E. $$
For the first estimate use $B=z^{-p}Fg^{2p}$ on the negative
modes only. The sum of magnitudes of the first $p$ coefficients
of $g^{2p}$ is at most $R^3$ by Cauchy at $.1$ since
$pR(1.2)^{2p}\le R^3$. Their imaginary parts cost at most
$pR^4\sqrt E$ since $P^{2p}$ is real. For the second use
$2pC=[z]Bg^{-2p}$, noting $[z]g^{-2p}=2ps$ is real.

When $s<.8$ the result follows strictly using $d_0$ alone.
Otherwise $\Re C>1/2$ and
$|C|-\Re C\le|\Im C|^2\le R^{15}h^2+R^{-39}E$.
In (2) the negative term is at worst
$-R^{20}h^2-R^{-36}E$. For $1\le j<p$, $\lambda_j\ge1/(2p)$
since its binomial difference is a positive integer. Hence
$$ \sum_{j=1}^{p-1}\lambda_j(|d_j|-(-1)^j\Re d_j)
 \ge\frac{R^{35}}{4p}\sum_{j=1}^{p-1}(\Im d_j)^2
 \ge R^{33} h^2. $$
This proves the row, with strictness unless $E=h=0$ and all
signed lower coefficients are nonnegative real in this normalization.

Pass to the original function by dilation as in tilted_zero.md.
The normalizing output factors have finite nonzero limiting
modulus by the first nonvanishing coefficient and the product
of the nonzero roots. Equality therefore forces $g=P$ in a limiting
rotation, and $B$ is then real and even. In particular $F$ after
normalization is a polynomial in $K=z/(1-z)^2$, because
$F=K^pD(-1/K)$. Conversely these calibrated examples with aligned
signs attain equality by the coefficient identity.

Run python3 -B tilted_cluster.py for auxiliary exact checks of
the binomial identity and Fourier solve through $p=40$, and
scalar budget checks. The analytic proof is informal, outside Lean.
