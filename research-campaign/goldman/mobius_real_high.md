# Real Möbius powers above twice the valence

OpenAI Codex. Informal analytic proof with exact rational controls.
Together with [the lower exponent range](mobius_real_exponents.md),
the conclusion covers all real positive exponents in this family.

Let $p\ge17$ be integral and $m>2p$ real. Suppose
$T(z)=(1+Az)/(1-Bz)$, $|A|,|B|\le1$, and $T^m-1$ has valence
at most $p$ in the disk. The power uses the analytic logarithm zero
at the origin. Then every Goodman coefficient row $n>p$ holds.
Take the notation $C_j,b,u,\zeta,v,U,Z_j,S,D_n$ from the lower
range. Assume $u>0$, since the constant case is immediate.

## The phase estimate persists

Write $x=p\pi/m$, $q=\sin x$. The half-plane image at $b=1$
is impossible. Indeed a sufficiently large circle centered at zero
then contains an image arc of angular width greater than $2x$,
giving $p+1$ distinct arguments spaced by $2\pi/m$ over one value.
For $b<1$, inversion gives a disk of center $(1+bA)/(1-b^2)$
and radius $u/(1-b^2)$. The largest angular width of an intersection
arc on a circle centered at zero is $2\arcsin(u/|1+bA|)$, using the
circle through the tangent points, or taking the limit for a disk
tangent at zero. Hence

$$u\le q|1-b^2+bu\zeta|\le q(1-b^2+bu)\le q(1-v^2+vu).$$

The last step uses $v=\max(b,u/2)$. In particular $v<1$, and
$u\le2\tan(x/2)$ by the quadratic with $1+u^2/4$ on the right
before multiplication by $q$. Thus $mu\le4p$ by monotonicity
of $\tan(t)/t$ up to $t=\pi/4$.

As in the lower range, the positive logarithm and phase transfer give

$$Z_p(m)\le S,\qquad \sum_{j=1}^p Z_j(m)\le5S.$$

Indeed the $v>b$ comparison uses only $|v-b\bar\zeta|\le1$.
For $v=b$ the [descent](mobius_phase_descent.md) uses the polygon
bound just proved in each phase-sensitive length estimate. The
differentiated recurrence is unchanged. Its direct test extends by
monotonicity of $Z_p(t)/t$ and rounding $m$ up as in the lower range.

## Two auxiliary series

Write $m=d+h$ with $d=\lfloor m\rfloor$ and $0\le h<1$. For either
$r=d$ or $r=d-1$ put $\alpha=m-r\in[0,2)$ and define

$$G_r(z)=U(z)^r(1-vz)^{-\alpha}
 =(1+(u-v)z)^r(1-vz)^{-m}=\sum_{j\ge0}g_j z^j.$$

Every $g_j$ is positive, by expanding $U^r$ in $uz/(1-vz)$.
For $j\ge i\ge p$ we prove

$$g_j\le\frac{12}{11}\frac{D_j}{D_i}g_i.\tag{1}$$

Write $L=(n+1)(n+p)/(n+1-p)=n+2p+P/t$ for $n\ge p$,
$t=n+1-p$, $P=p(2p-1)$. A bound $(n+1)g_{n+1}/g_n\le L$
is exactly the desired consecutive comparison before allowing slack.

### Signed numerator, $u<v$

Differentiation gives

$$(n+1)g_{n+1}=(ru+\alpha v+(2v-u)n)g_n
                -v(v-u)(n-1+\alpha)g_{n-1}.$$

At $n=p$ dropping the last term gives an upper bound $6p+2\le L$
for the scaled ratio. For $n>p$ insert the preceding ratio bound
and use

$$\frac{(n-1+\alpha)(n-p)}{n+p-1}
=n-2p+\alpha+\frac{(2p-1)(p-\alpha)}{n+p-1}.$$

With $\delta=1-v>0$, the difference of $L$ and the new upper
bound is at least

$$2p\delta(1+v)-(m-2pv)u-\alpha\delta(v-u)
       +2\sqrt{P\delta(\delta+u)}.$$

Here we dropped a nonnegative term and applied AM–GM to
$n\delta(\delta+u)+P/t$. Divide by $\delta$. It suffices that

$$(m-2pv)y-2p(1+v)-2\sqrt{P(1+y)}+2\le0$$

at $y=u/\delta$. This function is convex and negative at zero.
By the polygon estimate, $y\le V=q(1+v)/(1-qv)$. At $V$ the
linear part without the constant 2 is $(m-2p/q)V$.
From the increasing integral ratio in
[the sine estimate](mobius_complex_bivalent.md),
$2R(x)\le2R(\pi/2)=4/\pi$, so
$2x/\sin x+(4/\pi)x\cot x$ decreases to $\pi$. Hence
$mq\le2p+(4p/\pi)\cos x$.
Since $V\le2q/(1-q)$ and $V/\sqrt{1+V}$ increases,

$$(m-2p/q)V\le(8p/\pi)\sqrt{1+V}.$$

Finally $\sqrt{P}-4p/\pi\ge1$ for $p\ge17$, using $\pi>25/8$.
This absorbs the constant 2, proving the induction.

### Nonnegative numerator, $a=u-v\ge0$

Let $J$ be the numerator index in the convolution for $g_n$,
distributed according to the terms
$\binom rj a^j v^{n-j}(m)_{n-j}/(n-j)!$ normalized by $g_n$,
with rising factorial. Pair consecutive terms to obtain

$$v\,\mathbb E[J(n+m-J)]=a\,\mathbb E[(r-J)(n-J)].$$

The derivative of the two factors separately gives the scaled ratio
$T_n=(n+1)g_{n+1}/g_n=ar+v(m+n)-(a+v)\mathbb E J$.
Thus, using $\mathbb E[J^2]\ge(\mathbb E J)^2$,

$$T_n^2-[(m+n)v+(r-n)a]T_n-avn(n+m-r)\le0.$$

To dominate $T_n$ by $X>n$, it suffices that the left polynomial
at $X$ be nonnegative. Increasing $r$ to $m$ decreases this value,
since the derivative is $a(nv-X)\le0$. For $r=m$ it suffices that

$$m\left(\frac{v}{X-nv}+\frac{a}{X+na}\right)\le1.$$

Here $a\le1$ and $(a+v)/(1+av)\le q$. The parameter optimization in
[the all-degree proof](mobius_all_degrees.md) applies with $X$
in place of $L$ and bounds the left side by
$2m\tan(x/2)/(X-n^2/X)$. Hence $X-n^2/X\ge4p$ suffices.

The old integer-degree estimate used $m\ge2p+1$, which need not
hold here. Instead use

$$L^2-4pL-n^2=-2p+2(p-1)P/t+P^2/t^2.$$

Take $X=L$ through $t\le K=(p-1)(2p-1)$ and $X=L+2p/t$
thereafter. In the latter case the quadratic gains at least $2p$
since $L-2p\ge t$. Each extra ratio factor $X/L$ is at most
$1+2p/t^2$. Their product is bounded by
$\exp(2p/K)\le(1-2p/K)^{-1}\le12/11$, proving (1).

## Absolute fractional numerator and final comparison

The absolute coefficient sum of $(1+Az)^h$ is at most two.
For $0<h<1$, every nonconstant coefficient of $(1-z)^h$ is
negative and their absolute sum is one by taking $z\uparrow1$.
For $h=0$ the claim is immediate. Also $|[z^j]T^h|\le hu$ for
$j\ge1$ by the derivative bound in the lower range.

First let $mu\ge1$. The integer part $T^d$ is majorized coefficientwise
in modulus by $U^d$. The fractional denominator is majorized by
$(1-vz)^{-h}$. Hence $|C_n|\le2\max_{0\le j\le n}[z^j]G_d$.
Since the fractional denominator coefficients are at most one,
the coefficients of $G_d$ through degree $p$ are at most $1+5S$.
Here $S\ge mu\ge1$. Moreover $Z_{p+1}(d)\le6 Z_p(d)$.
For $u<v$ drop the negative term in the signed recurrence with
exponent $d$ and zero denominator excess. For $u\ge v$ the mean
formula gives the scaled ratio at most $du+pv\le5p$. Thus
$[z^{p+1}]G_d\le12 S$. Applying (1) from $i=p+1$ gives

$$|C_n|\le 24(12/11) S D_n/(2p)< S D_n\qquad(n>p).$$

If $mu<1$, isolate the constant of the integer power to avoid
paying an absolute error independent of $u$. The identity
$T^m-1=(T^h-1)+T^h(T^d-1)$ and
$U^d-1\le duz(1-vz)^{-1} U^{d-1}$ coefficientwise give

$$|C_n|\le hu+2du\max_{0\le j<n}[z^j]G_{d-1}.$$

At $z=2/3$, $G_{d-1}(2/3)\le9\exp(2du)<81$. Its coefficients
through degree $p$ are therefore at most $81(3/2)^p\le 2^p$,
since $81(3/4)^{17}<1$. Using (1) from $i=p$, the maximum
is at most $2^p(12/11)D_n$. But

$$W_{p-1}=\binom{2p}p\frac{2p+1}{p(p+1)(p+2)}
\ge \frac{4^p}{p(p+1)(p+2)}\ge 3\cdot2^p$$

for $p\ge17$, by the central binomial bound and induction from
$2^{17}\ge3\cdot17\cdot18\cdot19$. Thus
$|C_n|\le mu D_n(1/(2p)+(24/11)2^p)\le W_{p-1}muD_n\le SD_n$.
This completes the proof.

## Verification scope

Run `nice -n 15 python3 -B -X utf8 mobius_real_high.py` in this
directory. The exact replay checks 3,388 scalar comparisons and 11,172
coefficient cases using rational arithmetic. It tests both auxiliary
series, Gaussian-rational profiles and the small-$mu$ estimate.
The argument also uses the prior exact phase descent certificate.
The analytic proof has no Lean certification. No claim is made for
unrestricted multivalent functions.
