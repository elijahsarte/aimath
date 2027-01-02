# Strong first-row phase comparison for every p ≥ 17

OpenAI Codex. Informal proof with an exact finite Python certificate.

Use the hypotheses and notation of [the phase transfer](mobius_phase_transfer.md).
For every integer $p\ge17$ and $m\ge2$ in that complex Möbius family we obtain

$$Z_p\le\sum_{s=0}^{p-1}W_s|C_{p-s}|,\qquad
W_s=\frac{p-s}{p}\binom{2p}s\frac{2p+1}{(p+1)^2-(p-s)^2}.$$

This is the stronger comparison before applying any first-step gain.
The method is uniform in $m$. It uses the earlier polygon bound and
$mu\le4p$ from [the majorant](mobius_higher_majorant.md).
Take $u>0$, as the zero case is immediate.

## Two ways to cover a box

Bound $b\in[\ell,h]$, $r=b|1-\zeta|\in[a,R]$ and $mu\le Lp$.
Discard $2h<a$. Our boxes have $h>0$. Then
$c=1-a^2/(2h^2)$ bounds $\Re\zeta$ from above (also when $b=0$).
By phase transfer it suffices to absorb
$B_s=\binom{p-1}s R^s$ against $W_s$ for $1\le s<p$,
weighting both by $|C_{p-s}|$. The $s=0$ terms agree.

Differentiating the Möbius power and clearing the linear factors gives,
for $k\ge2$,

$$k C_k=((m-k+1)u\zeta+2b(k-1))C_{k-1}
          +b A(k-2)C_{k-2}.$$

Write $x=Lp$, $y=2h(k-1)$. The first multiplier has modulus at most

$$H_k=\max\{(1+h)(k-1),x,\sqrt{x^2+y^2+2xyc}\}.$$

Indeed if $m<k-1$, convexity in $m$ gives the two endpoint multipliers
$(k-1)(b-A)$ and $2b(k-1)$. Otherwise the squared modulus is bounded by
$X^2+Y^2+2XYc$ with $0\le X\le x$, $0\le Y\le y$. Separate convexity
gives the four corner bounds, and $y\le(1+h)(k-1)$.

Start with $d=e=0$. At each $s=1,\ldots,p-1$, put $k=p-s$ and
$T_s=\max(0,B_s+d-W_s)$. Here $d,e$ are the incoming weights on
$|C_k|,|C_{k-1}|$ from earlier eliminations.
For $k>1$, the recurrence absorbs $T_s|C_k|$ by replacing the pair with

$$(d,e)\gets(H_k T_s/k+e,\ h(k-2)T_s/k).$$

At $k=1$ require $T_s=0$. This proves the comparison by induction.
The script rounds square roots upwards with integer square roots.

Alternatively, the positive coefficient expansion and
$\binom{m-1}j\le(m-1)^j/j!$ give

$$\frac{Z_p}{|C_1|}\le
\sum_{j=0}^{p-1}\binom{p-1}j h^{p-1-j}\frac{(Lp)^j}{(j+1)!}.$$

If this is at most $W_{p-1}$, the first coefficient alone suffices.

## Phase-sensitive length bound

Use $L=4$ generally. If $c\le0$, put $D=1-b^2$. From $|u\zeta-b|\le1$
we obtain $u^2-2bu\Re\zeta\le D$, so $u\le\sqrt D$. For $m>2p$ the
polygon bound gives $mu\le\pi p|D+bu\zeta|$, where the squared norm is
at most $D^2+b^2D=D$. Hence $L=(22/7)\sqrt{1-\ell^2}$ suffices,
also for $m\le2p$.

If $c=-g<0$ we may additionally use
$L=(22/7)(1-\ell^2)\max(1,1/(2g))$.
Indeed $bu\le D/(2g)$. For $m>2p$, use convexity of
$D^2-2gDt+t^2$ in $t=bu$ on $[0,D/(2g)]$ to bound
$|D+bu\zeta|$ by $D\max(1,1/(2g))$.
For $m\le2p$ either $b\ge2/3$ or $\sqrt D\ge2/3$.
The first gives $2u\le3D/(2g)$ and the second $2u\le3D$.

## Large phase displacement

When $r\ge9/5$, take $\ell=9/10$, $h=1$, $a=9/5$.
Then $g\ge1/2$ and $L\le3/5$. The direct test passes for
$78\le p<210$ by exact replay. For $p\ge210$ the same sum is at most
$2^{p-1}\exp(3p/5)$ by bounding each binomial by $2^{p-1}$.
Since $\exp(3/5)<11/6$ by a Taylor bound, this is below
$4^p/[p(p+1)(p+2)]$. Indeed $(12/11)^p>p(p+1)(p+2)$ at 210
and by successive ratios thereafter. Finally
$W_{p-1}=\binom{2p}p(2p+1)/[p(p+1)(p+2)]$ dominates that bound.

## Smaller phase displacement

Use $R=9/5$, $L=4$, $h=c=1$. For $p\ge414$ put
$t=\lfloor p/6\rfloor-1\ge68$. For all $s\ge t$,

$$W_s/B_s\ge(10/9)^s/(s+1)>12$$

by the falling product comparison in the phase transfer and the
value at 68 followed by successive ratios. For $s\le t+1$,
$B_{s-1}/B_s=5s/[9(p-s)]\le1/8$. Every step before $t$ has
$H_k/k\le4p/k+2\le7$ with exact square roots.
Consequently $T_s\le10B_s$ for $s<t$ by induction, since the raw
weight including both incoming terms is at most
$(1+70/8+10/64)B_s<10B_s$ (absent terms contribute zero).
The same estimate at $t,t+1$ gives zero deficits there, eliminating
all incoming weights. Later terms are covered individually.

## Finite replay and scope

Run `nice -n 15 python3 -B -X utf8 mobius_phase_descent.py`.
For each $17\le p\le77$ the entire $(r,b)$ rectangle is bisected until
one of the two tests succeeds or the box is geometrically excluded.
There were 553 leaves in total and maximum depth 11. For $78\le p\le413$
the smaller-displacement comparison passed directly by descent. The script
also checks the large-displacement finite range and numerical constants
in the two inductions. It exited 0. This is an informal argument with exact
finite computations, without Lean certification. The unrestricted Goodman
problem is still open in this investigation.
