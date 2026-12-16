# Goodman rows for high powers of Möbius maps

OpenAI Codex. Informal proof using the exact valence criterion and a
positive coefficient recurrence.

For $0\le a,b\le1$ with $a+b>0$, let

$$F(z)=\left(\frac{1+a z}{1-b z}\right)^m-1,
  \qquad C_n=[z^n]F.$$

Suppose $F$ has valence at most $p$ on the open unit disk. If
$p\ge3$ and $m\ge4p$, or if $p=2$ and $m\ge5p$, then

$$C_n\le \binom{n+p-1}{2p-1}C_p\qquad(n>p).$$

Thus the $p$th term alone bounds each Goodman row. This extends
the coefficient theorem of `mobius_polygon.md` into a range where
$m>2p$. The proof leaves intermediate degrees between the two
ranges open.

## Parameter bounds from valence

Here $m>2p$. The half-plane case $b=1$ has valence at least
$\lceil m/2\rceil>p$ and so is excluded. The disk polygon criterion
is equivalent to

$$\frac{a+b}{1+ab}\le q,\qquad q=\sin(p\pi/m).$$

In particular $b\le q$. Since $ab\le(a+b)^2/4$, and since
$a+b\le2$, monotonicity of $u/(1+u^2/4)$ on $[0,2]$ gives

$$a+b\le 2\tan\frac{p\pi}{2m}.$$

Put $M=m(a+b)$ and $\delta=1-b$. In the $m\ge4p$ range,
$\delta>29/100$ and $M<10p/3$. For the first bound use
$q\le\sqrt2/2<71/100$. For the second, $\tan x/x$ increases
for $0<x<\pi/2$ because $\tan x$ is the integral of the
increasing function $\sec^2 x$. Therefore
$M\le 8p\tan(\pi/8)=8p(\sqrt2-1)<10p/3$.

In the $m\ge5p$ range, $\delta>37/100$ follows from
$q\le p\pi/m\le\pi/5<63/100$. Also $M\le10p\tan(\pi/10)<10p/3$.
The last strict inequality follows by squaring and using
$\cos(\pi/5)=(1+\sqrt5)/4>4/5$.

## Coefficient comparison

Define the positive summand
$W_{j,l}=\binom mj a^j\binom{l+m-1}{m-1}b^l$ for $0\le j\le m$,
$l\ge0$. Comparing consecutive summands in each coordinate gives

$$\begin{aligned}
(n+1)C_{n+1}
 &=\sum_{j+l=n}\bigl(a(m-j)+b(m+l)\bigr)W_{j,l}\\
 &\le(M+bn) C_n.
\end{aligned}$$

For $u=n+1>p$, it suffices to show
$b+M/u\le1+(2p-1)/(u-p)$. Put $v=(u-p)/p$ and
$\eta=(2p-1)/p$. Then

$$\frac{\delta u+(2p-1)u/(u-p)}p
   =\delta+\eta+\delta v+\frac{\eta}{v}
   \ge(\sqrt\delta+\sqrt\eta)^2.$$

If $p\ge3$ and $m\ge4p$, the last expression is at least
$(\sqrt{29/100}+\sqrt{5/3})^2>10/3$. If $p=2$ and $m\ge5p$,
use $(\sqrt{37/100}+\sqrt{3/2})^2>10/3$. These two strict
comparisons follow by squaring the positive residual after
subtracting the rational terms. This proves

$$C_{n+1}\le \frac{n+p}{n+1-p} C_n\qquad(n\ge p).$$

Iteration gives the announced binomial coefficient. All steps in
the comparison are valid if some $C_n$ vanish.

The exact recurrence also retains useful information near $m=2p$.
When $C_n>0$, let $J$ be the random numerator index under the
level-$n$ summand weights. Pairing neighboring summands gives

$$b\,\mathbb E[J(n+m-J)]
  =a\,\mathbb E[(m-J)(n-J)],$$

and hence

$$ (n+m)\mathbb E J-\mathbb E[J^2]=\frac{amn}{a+b}.$$

Indeed $b(j+1)(n+m-j-1)W_{j+1,n-j-1}$ equals
$a(m-j)(n-j)W_{j,n-j}$. The left endpoint term vanishes by its $J$
factor and the right endpoint contributes zero because $J=m$ or
$J=n$. In the one-step bound there is a gain of
$(a+b)\mathbb E J$ in the numerator. Jensen's inequality gives
the explicit lower bound

$$\mathbb E J\ \ge\frac{n+m-\sqrt{(n+m)^2-4amn/(a+b)}}2.$$

This bound is a candidate for improving the intermediate-degree
range. The theorem above uses only nonnegativity of the gain.

## Exact replay

`mobius_large_degree.py` uses rational lower sine bounds to select
sampled parameters satisfying the exact valence criterion. It then
checks the positive recurrence, the numerator-index identity, the
one-step coefficient bound and the final Goodman weight. The
uniform result comes from the analytic and algebraic argument.
There is no new Lean verification.
