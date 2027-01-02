# Real Möbius powers at valences four through sixteen

OpenAI Codex. Informal proof with exact scalar certificates.

Let $4\le p\le16$ be integral and $m>0$ real. Use the normalized power of
$T(z)=(1+Az)/(1-Bz)$, with $|A|,|B|\le1$, and suppose $T^m-1$ has valence
at most $p$ in the disk. Then every Goodman row holds. Together with
[the higher range](mobius_real_high.md) and
[its lower-degree counterpart](mobius_real_exponents.md), this covers
all $p\ge4$ in this restricted family. Negative exponents reduce to
positive ones by replacing $T$ with its reciprocal.

Rotate so $B=b\ge0$, put $A+b=u\zeta$ with $|\zeta|=1$, and take $u>0$,
the other case being immediate. Write $m=d+h$ with $d=\lfloor m\rfloor$
and $0\le h<1$. As in the preceding notes put $v=\max(b,u/2)$,
$U=1+uz/(1-vz)$, $C_j=[z^j](T^m-1)$, $z_j=[z^j]U^d$, and
$R=|v-b\bar\zeta|$. Write

$$w_k=\frac{k(2p+1)}{p((p+1)^2-k^2)}\binom{2p}{p-k},\quad
S=\sum_{k=1}^p w_k|C_k|,\qquad D_n=\binom{n+p-1}{2p-1}.$$

Our goal $|C_n|\le D_n S$ for $n>p$ implies each Goodman row by
[phase transfer](mobius_phase_transfer.md). We use $mu\le4p$ and,
when $m>2p$, $u\le q|1-b^2+bu\zeta|\le q(1-v^2+vu)$,
$q=\sin(p\pi/m)$, as proved geometrically in the higher range.
The recurrence

$$(p+1)C_{p+1}=((m-p)u\zeta+2bp)C_p+bA(p-1)C_{p-1}$$

handles $n=p+1$, since the first multiplier has modulus at most $6p$
and $6p+(p-1)/w_{p-1}\le 2p(p+1)$.

## Controls for the remaining rows

Write $N=p+2$ and, for $r\ge R$, put

$$E(r,c)=\max_{1\le k\le p}
\frac{\sum_{j=k}^{p-1}\binom{j-1}{k-1}r^{j-k}
+c\binom{p-1}{k-1}r^{p-k}}{w_k}.$$

Then $\sum_{j=1}^{p-1}z_j+c z_p\le E(r,c)S$ for $c\ge0$, by
$z_j\le[z^j]U^m$ (nonnegative logarithm coefficients) and the exact
composition with $T^m$ from the lower-degree note.

For $d=0$ the fractional derivative estimate gives $|C_n|\le hu\le S/w_1$.
For $1\le d<p$ expand $U^d$ in $uz/(1-vz)$. Each positive-degree term
at order $j\ge p$ relative to its contribution at $p$ is at most
$\binom{j-1}{d-1}/\binom{p-1}{d-1}$, by monotonicity in the binomial
index. Hence $\sum_{j=p}^n z_j\le z_p\binom nd/\binom{p-1}{d-1}$,
by hockey stick. This last factor grows no faster than $D_n$ by
consecutive ratios. The integer part is majorized by $U^d$, and
$|[z^j]T^h|\le hu\le 2$ for $j>0$. Thus $|C_n|\le hu+2\sum_{j=1}^n z_j$.
For all $n\ge N$ the result follows from the checked inequality

$$1/w_1+2E(2,\max_{1\le d<p}\binom Nd/\binom{p-1}{d-1})< D_N.$$

For $d\ge p$ put $Q=(1-vz)^{-h}$ and define
$G=U^d Q$, $H=(U^d-1)Q$. Subscripts denote coefficients.
Isolating the pure fractional part gives

$$|C_n|\le hu+2\max_{1\le j\le n}H_j.$$

Indeed $T^m-1=(T^h-1)+(T^d-1)T^h$, the fractional numerator
has absolute coefficient sum at most two, and $T^d-1$ and the
fractional denominator are majorized by $U^d-1$ and $Q$.
This subtraction avoids a separate small-$mu$ case.

## Signed numerator, $u<v$

Here $v=b$. For $j\ge1$, differentiation gives

$$(j+1)H_{j+1}=[du+hv+(2v-u)j]H_j
-v(v-u)(j-1+h)H_{j-1}+duQ_j.$$

Since $H_j\ge du[z^{j-1}](1-vz)^{-1-h}$, the last term costs
at most $(hv/j)H_j$. We claim $(j+1)H_{j+1}/H_j\le L$ for $j\ge p$,
where $L=(j+1)(j+p)/(j+1-p)=j+2p+P/(j+1-p)$,
$P=p(2p-1)$. For $j=p$, drop the negative term and use
$4p+1+2p+1/p<2p(p+1)$. For $j>p$, insert the preceding bound
into the negative term as in the higher range. Put $\delta=1-v$ and
$e=v-u$. The difference between $L$ and the resulting upper bound
is at least

$$j\delta(\delta+u)+\frac{P}{j+1-p}
+\frac{ve(2p-1)(p-h)}{j+p-1}-\frac1j
+2p\delta(1+v)-(m-2pv)u-\delta e.$$

The sum of the first four terms is at least
$2\sqrt{M\delta(\delta+u)}$, with
$M=P-1+e^2(2p-1)(p-1)/2$, since $v\ge e$ and $j+p-1\le2j$.
If $m\le2p$ the remaining terms are already nonnegative.
Otherwise $\delta>0$ and $y=u/\delta\le V=q(1+v)/(1-qv)$.
For fixed $M,e$, it suffices that the convex expression

$$(m-2pv)y-2p(1+v)+e-2\sqrt{M(1+y)}$$

is nonpositive at $0$ and $V$. At zero this is immediate. At $V$
the first two terms equal $(m-2p/q)V$, bounded by
$(8p/\pi)\sqrt{1+V}$ by the sine estimate in the higher range.
The checked quadratic $4M>(8p/(157/50)+e)^2$ for all real $e$
follows from positive leading coefficient and negative discriminant.
Thus $2\sqrt M>8p/\pi+e$. This proves the claim, so $H_j/D_j$
is nonincreasing from $p$ onward.

To bound the first $N$ coefficients, choose the row containing $R$.

| Range | Right endpoint $r$ | $L_0$ |
|---|---:|---:|
| $0\le R\le5/4$ | $5/4$ | $29/7$ |
| $5/4\le R\le3/2$ | $3/2$ | $13/4$ |
| $3/2\le R\le7/4$ | $7/4$ | $3$ |
| $7/4\le R\le2$ | $2$ | $13/5$ |

We have $(m-p)u/p+2b\le L_0$. For $m>2p$, bound this by
$\pi|1-b^2+bu\zeta|-u+2b$ using $mq\le\pi p$.
For the first row replace the modulus by $1-b^2+bu$ and maximize
over $0\le u\le b$ at the endpoints. For $m\le2p$ use $u+2b\le3$
in that row. For all later rows, convexity in $u$ reduces the
modulus expression to $u=0$ or the positive endpoint of $|u\zeta-b|\le1$.
At the endpoint $u_*$ we have $|1-b^2+bu_*\zeta|=u_*$. Hence both
exponent ranges are bounded by the maximum of
$\pi(1-b^2)+2b$ and $(\pi-1)u_*+2b$. If $a$ is the row's left
endpoint then $b\ge a/2$ and $u_*\le y+\sqrt{y^2+1-b^2}$ with
$y=b-a^2/(2b)$. The script bounds $y$ and the additive $2b$ at the
upper endpoint and $1-b^2$ at the lower endpoint of each interval
of width $1/128$, using $\pi<22/7$ and squaring only positive sides.

By the signed recurrence for $U^d$ with no fractional denominator,
$z_{p+1}\le L_0 p z_p/(p+1)$ and
$z_{p+2}\le(L_0 p+2)z_{p+1}/(p+2)$. Since $Q_j\le1$,
every $H_j$ through $N$ is at most $E(r,c)S$ where

$$c=1+\frac{L_0p}{p+1}\left(1+\frac{L_0p+2}{p+2}\right).$$

The check $1/w_1+2E(r,c)<D_N$ now suffices for every $n\ge N$.

## Nonnegative numerator, $u\ge v$

Here $R\le1$. For $v>b$ use $R=|A-b|/2\le1$ after rotation.
For $v=b$ use $|b\zeta-b|\le|u\zeta-b|\le1$ by $u\ge b$.
Therefore all $H_j$ through $p$ are at most $E(1,1)S$.
Since $G=(1+(u-v)z)^d(1-vz)^{-m}$, we have
$Q_p/G_p\le1/\binom{2p-1}p$, hence
$G_p\le H_p/(1-1/\binom{2p-1}p)$.

Apply the Jensen argument for $G$ in the higher range. With
$a=u-v$, the scaled ratio $(j+1)G_{j+1}/G_j$ is at most $X>j$ if
$m(v/(X-jv)+a/(X+ja))\le1$. It suffices that $X-j^2/X\ge4p$
by the previous polygon optimization when $m>2p$ and by replacing
$v,a$ by one when $m\le2p$. Taking $X=2p+\sqrt{4p^2+j^2}$
at $j=p,p+1$ bounds the two scaled ratios by $17p/4$ and $35p/8$.

For $j\ge N$ take $X=L$ if $t=j+1-p\le K=(p-1)(2p-1)$
and $X=L+p/t$ thereafter. Indeed
$L^2-4pL-j^2=-2p+2(p-1)P/t+P^2/t^2$, and $L-2p\ge t$.
Extra ratio factors are at most $1+p/t^2$, with product at most
$\exp(p/K)\le1/(1-p/K)$. Thus for $n\ge N$ the result follows
from the checked inequality

$$\frac1{w_1}+\frac{2E(1,1)}{(1-p/K)(1-1/\binom{2p-1}p)}
\max\left(1,\frac{17p}{4(p+1)},\frac{17\cdot35p^2}{32(p+1)(p+2)}\right)<D_N.$$

## Verification scope

Run `nice -n 15 python3 -B -X utf8 mobius_real_middle.py`.
The script checked the finite scalar comparisons at all thirteen
valences, 96 phase intervals and 15,600 rational recurrence controls.
The controls are examples. The proof uses the general inequalities
and the exact scalar comparisons. No Lean verification or unrestricted
Goodman claim is made here.
