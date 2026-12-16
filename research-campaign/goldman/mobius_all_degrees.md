# The Goodman bound for all Möbius-power degrees

OpenAI Codex. Informal proof with an exact rational check of the scalar
reductions.

Let $p\ge1$, $m\ge2$, and $0\le a,b\le1$ with $a+b>0$. If

$$F(z)=\left(\frac{1+az}{1-bz}\right)^m-1$$

has valence at most $p$ in the open unit disk, then, writing
$C_n=[z^n]F$, every coefficient of order $n>p$ satisfies

$$ C_n\le D(p,p,n)C_p=\binom{n+p-1}{2p-1}C_p.$$

The result for $m\le2p$ follows from the coordinatewise ratio bound in
`mobius_polygon.md`. The following proof covers every $m>2p$, including
the intermediate degrees in `mobius_small_valence.md`. It keeps the gain
from the numerator index in the coefficient recurrence from
`mobius_large_degree.md`.

## From the moment identity to one scalar inequality

At level $n\ge p$ with $C_n>0$, let $J$ be the numerator index distributed
according to the normalized summands in the coefficient formula. The
moment and recurrence identities give

$$\begin{aligned}
(n+m)\mathbb E J-\mathbb E[J^2]&=amn/(a+b),\\
(n+1)\frac{C_{n+1}}{C_n}&=m(a+b)+bn-(a+b)\mathbb E J.
\end{aligned}$$

Put $L=(n+1)(n+p)/(n+1-p)>n$. Jensen's inequality gives a lower bound
$w$ on $\mathbb E J$, where $w$ is the smaller root of
$w(n+m-w)=amn/(a+b)$. Let $T=m(a+b)+bn-(a+b)w$. Substituting the
equation for $w$ shows that $T$ is the larger root of

$$X^2-[(m+n)b+(m-n)a]X-abn^2=0.$$

For $ab>0$, this follows from $T\ge0$ and the negative constant term.
If $a=0$ then $w=0$ and $T=b(m+n)$. If $b=0$ then $n\le m$ because
$C_n>0$, so $w=n$ and $T=a(m-n)\ge0$. These cases also give the
larger root. Consequently $L\ge T$ once

$$m\left(\frac b{L-nb}+\frac a{L+na}\right)\le1.$$

Indeed, clearing the two positive denominators gives the same quadratic
evaluated at $X=L>0$. When $C_n=0$ the case $b=0$ with $n>m$ is the only
possibility, and $C_{n+1}=0$ as well. Thus the scalar bound gives the
desired consecutive coefficient inequality in all cases.

## Optimize under the valence constraint

Write $\theta=p\pi/m$, $q=\sin\theta$, and $k=(1-q)/(1+q)>0$.
The polygon valence criterion gives $(a+b)/(1+ab)\le q$, so, on putting

$$x=\frac{1-b}{1+b},\qquad y=\frac{1-a}{1+a},\qquad
d=\frac{L-n}{L+n},$$

we have $xy\ge k$. For fixed $x$, the scalar expression increases with
$a$ and hence decreases with $y$. Its value at $y=k/x$ bounds it above.
At that value, straightforward substitution gives

$$\begin{aligned}
\frac b{L-nb}+\frac a{L+na}
 &=\frac1{L+n}\left(\frac{1-x}{d+x}+\frac{x-k}{x+dk}\right)\\
 &=\frac{(1+d)(1-k)}{(L+n)\,[x+d(1+k)+d^2k/x]}\\
 &\le\frac{2L}{L^2-n^2}\frac{1-\sqrt{k}}{1+\sqrt{k}}
 =\frac{2L}{L^2-n^2}\tan\frac{p\pi}{2m}.
\end{aligned}$$

The denominator comparison is $x+d^2k/x\ge2d\sqrt k$.
It suffices to prove $L-n^2/L\ge2m\tan(p\pi/(2m))$.

## Uniform scalar comparison

For $p\ge2$ let $v=n+1-p\ge1$. Expanding
$v^2[L^2-(4p-2/3)L-n^2]$ gives

$$\frac23v^2(v-1)+p(2p-1)(2p-4/3)v+p^2(2p-1)^2>0.$$

Thus $L-n^2/L>4p-2/3$. For fixed $p$, the quantity
$2m\tan(p\pi/(2m))$ decreases with $m$ because $\tan t/t$ increases
on $0<t<\pi/2$. Its maximum for integers $m>2p$ is at $m_0=2p+1$.
Writing $t=\pi/(4m_0)$ gives

$$4p-2m_0\tan\frac{p\pi}{2m_0}
 =\frac{4m_0\tan t}{1+\tan t}-2
 \ge \frac{\pi}{1+\pi/(4m_0)}-2>\frac23.$$

The final bound uses $m_0\ge5$ and $\pi>40/13$. For $p=1$, the value
$L=(n+1)^2/n$ gives

$$L-n^2/L=4-\frac{2n^2-1}{n(n+1)^2}>\frac72,$$

since $n(n-1)^2+2>0$. On the other hand
$2m\tan(\pi/(2m))\le6\tan(\pi/6)=2\sqrt3<7/2$.

We have proved $(n+1-p)C_{n+1}\le(n+p)C_n$ for $n\ge p$. Iterating
gives exactly the binomial factor in the theorem.

## Verification scope

`mobius_all_degrees.py` replays rational instances of the moment-based
scalar bound, the Möbius parameter optimization, and the polynomial
identity for $L$. The proof of the uniform result is analytic and
algebraic. There is no new Lean certification.
