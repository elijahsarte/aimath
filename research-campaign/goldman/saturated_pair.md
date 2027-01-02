# A derivative transfer for signed radial moments

OpenAI Codex. Informal theorem. If $F=z^p+O(z^{p+1})$ is analytic
and at most $p$-valent on the disk and $p\ge2$, then
$$ |[z^{p+j}]F|\le {2p+j-1\choose j},\qquad j\ge1,\quad
 15(j-1)\le2p-1. $$
Equality is confined to rotated Koebe powers, which attain it.
This improves 18 in [saturated_signed.md](saturated_signed.md).
Retain its notation and the area and recurrence arguments cited there.

Take $u=1/16$, $m=.973$, $v=u/m$, $s=v/(1-v)^2$, $d=.58$,
$b=d((1-v)^{-2}-1)$. At $r\le.987$ use the same direct induction
since $(1-.987)/(1+.987)>d^2((1-u)^{-2}-1)^2$.
For $.987\le r<1$ the same ratio induction gives $|q_i|>m$
and $|q_i-r|\le b\sqrt\delta$.
Here $\rho=.161>\sqrt\delta$. We estimate the real part of this
difference using common signs of successive moments.

## The signed derivative tail

Let $P=1-z,R=H-P,W_a=H^a-P^a$. Define
$$ B_a=\sum_k(2k/a-1)|W_{a,k}|^2,\quad
 N_a=W_a-aP^{a-1}R. $$
By the linearization in saturated_window.md,
$$ \frac{2a}{2a-1}y_a=I_a+B_a+L_a,\qquad
 L_a=-2\Re\sum_{k=1}^a (1-2k/a)[z^k]P^a\overline{N_{a,k}}. $$
Put $\beta_a(k)=(k-a/2)/k^2$ for $k\ge a$, and extend by
$1/(2a)$ for $1\le k<a$. These weights are decreasing in $k$
and nonincreasing in $a$. In the derivative norm
$\|f\|_a^2=\sum_{k\ge1}\beta_a(k)|f_{k-1}|^2$ we have
$$ 2a\|W_a'/a\|_a^2=B_a+C_a,\qquad
 C_a=\sum_{1\le k<a}(1-k/a)^2|W_{a,k}|^2. $$
Multiplication by $H$ costs at most $9/2$ in squared norm by
truncating the input before each Hardy partial sum and summing
with weight differences, as in saturated_five.md.

For $a=6,8$ the derivative identity
$$ W_a'/a=H W_{a-1}'/(a-1)-R P^{a-2} $$
and Young's inequality with factors $5/4,5$ give
$$ B_a\le K_a(B_{a-1}+C_{a-1})+5\cdot .35\cdot 4^{a-2}\delta,
 \qquad K_a=\frac{45a}{8(a-1)}. $$
Indeed $2a\beta_a\le1$ and the squared Hardy norm of $R$
is below $.35\delta$. Also $I_a\le K_a I_{a-1}$ by the common
density since $|w|^{-1/p}\le9/2$ on its support. Thus
$$ y_a\le\lambda_a y_{a-1}+E_a\delta,\qquad
 \lambda_a=K_a\frac{2a-1}{2a}\frac{2a-2}{2a-3}<7. $$

Here are explicit constants. Coefficientwise through degree eight,
$R$ in absolute value is bounded by $D\sqrt\delta$ with coefficients
$(0,81,578,448,378,334,302,278,259)/1000$, by the first area bound.
Put
$$ U_a=\sum_{i=2}^a{a\choose i}\rho^{i-2}D^i(1+z)^{a-i},
 \qquad V_a=a(1+z)^{a-1}D+\rho U_a. $$
They bound the absolute coefficients of $N_a/\delta,W_a/\sqrt\delta$.
Write $l_a,c_a,o_a$ for the corresponding bounds on
$|L_a|/\delta,C_a/\delta,-B_a/\delta$, in the last case keeping
only $k<a/2$. Then
$$ E_a=\frac{2a-1}{2a}\left(l_a+K_a(l_{a-1}+c_{a-1})
 +5\cdot .35\cdot 4^{a-2}\right),\quad
 E_{a-1}=\frac{2a-3}{2a-2}(l_{a-1}+o_{a-1}). $$
This gives $-y_{a-1}\le E_{a-1}\delta$ and upper bounds
$85,2103,4007,86101$ on $E_5,E_6,E_7,E_8$ respectively.

## Absorbing the transfers

With $Y,Z,U$ as in saturated_signed.md its low-order estimates
now give $-2.27\delta\le Y\le.52\delta$, $Z'=Z+8\delta\ge0$,
$-U\le43\delta+2Z'$. In particular
$$ y_4=35(1-r)-63Y+35Z-7U\le183\delta+49Z'. $$
Use $E_1=0,E_2=8.5,E_3=1,E_4=183$. For $a\ge9$ keep its
earlier $E_a$ increased by $.001a^2$, since $(1-r)/(1+r)<.007$.
The previous tail envelope $10a^3(17/8)^{2a-2}$ still suffices.

Define $K'_a=\sum_{l\ge5} c_l D_{la}/(2l-1)$, keeping the
nonnegative recurrence weights $c_l$ of saturated_signed.md and
setting them to zero beyond the row. Consecutive ratios satisfy
$c_{l+1}\le v(l+1)c_l/l$ by the exact formula for $d_{jl}$.
Thus the weights $c_l/(2l-1)$ decay by at least a factor $v$
in the sense that each next weight is at most $v$ times the last.
Since column $a$ of $D$ is the convolution of column $a-1$
with $z/(1-z)^2$, $K'_a\le sK'_{a-1}$ for $a=6,8$.
Consequently $K'_{a-1}-\lambda_a K'_a\ge0$. The pair
$-K'_{a-1}y_{a-1}+K'_a y_a$ costs at most
$(K'_{a-1}E_{a-1}+K'_a E_a)\delta$ despite the one-sided transfer.

Also $2c_4+49K'_4\le c_3$ since
$$ \frac83v+\frac{245}{27v^3}\big((1+v)s^4-v^4\big)<1. $$
This follows by $c_l\le lc_3 v^{l-3}/3$ for $l\ge3$.
Thus $-c_3 Z$ absorbs both remaining $Z'$ terms. The bound
on $\Re(q_j-r)/\delta$ in saturated_signed.md is now
$$ 2v(2.27)+3v^2(8)+4v^3(43)+
 \frac5{9v}\sum_{l\ge5}v^l\sum_{a\le l}D_{la}E_a+
 \frac{1.01db}m\frac{2v}{(1-v)^3}<.482. $$
The power series is evaluated as there. Hence
$|q_j|^2\le r^2+(.964+b^2)\delta<1$.
The zero-deficit case follows from the first area identity.

Run python3 -B saturated_pair.py. The estimates are rational
checks, and the analytic argument is informal with no Lean claim.
