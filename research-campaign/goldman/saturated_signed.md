# Signed inversion more than doubles the saturated window

OpenAI Codex. Informal theorem. Suppose $F=z^p+O(z^{p+1})$ is
analytic and at most $p$-valent in the disk, $p\ge2$. Then
$$ |[z^{p+j}]F|\le {2p+j-1\choose j},
\qquad j\ge1,\quad 18(j-1)\le 2p-1, $$
with equality precisely at rotated Koebe powers. This replaces
39 in [saturated_window.md](saturated_window.md) by 18.
We retain its area estimates, triangular inversion and recurrence.
The new ingredient is to use only one sign of each moment and
absorb an uncontrolled fourth-order term into the third.

## Low orders

Write $H=(z^p/F)^{1/(2p)}=1-rz+\sum_{k\ge2}b_kz^k$ after rotation,
$x=r^2,\ \delta=1-x$. Suppose $.99\le r<1$.
Put $Y=\Re b_2,Z=\Re b_3,U=\Re b_4$.
From (1) of [saturated_third.md](saturated_third.md) and $M_2\ge0$,
$$ -2.25\delta\le Y\le .52\delta. $$
The cubic expansion gives
$$ 0\le M_3\le 6\delta-(6+12x)xY+6r^3 Z, $$
so $-Z\le \delta/r^3-(1+2x)Y/r\le8\delta$.

Use the transfer in [saturated_quartic.md](saturated_quartic.md),
which uses only the area assumptions on $H$. In particular
$T_4\le9T_3+52\delta$, and $I_4\le6I_3$ by the radial density.
Thus $M_4\le9M_3+52\delta$. Expanding $M_4$ with the same $f,V$
as there gives
$$
 M_4=1+8x-8x^3-x^4-(48+24x)x^2Y+(16+24x)r^3Z
 -8x^2U-12x^2\Re(b_2^2)-8|f|^2-|V|^2.
$$
The first four terms have nonnegative sum. Use $8|f|^2\le26\delta$,
$|V|^2\le92\delta$ and $12|b_2|^2\le4\delta$. Consequently
$$ -U\le 57\delta+\kappa Z,\qquad
 \kappa=(38-24x)/(8r)\in[7/4,2]. $$
Indeed the numerator of the constant over $8x^2$ is bounded by
$52+54+26+92+4+90(2.25)$ since the coefficient of $-Y$ is
$54x+60x^2-24x^3\in[0,90]$.

## Signed inversion

Use $P=1-z, R=H-P, C=17/8$ and $x_l,y_a$ from saturated_window.md.
Its inversion gives
$$ -(2l-1)\Re b_l=\sum_{a=1}^l(-1)^a D_{la}y_a,\qquad
 D_{la}=[z^l](1+z)(z/(1-z)^2)^a\quad(l\ge2). $$
Every $D_{la}$ is nonnegative. To bound $(-1)^a y_a$ above by
$E_a\delta$ take $E_1=0,E_2=8.5,E_3=1$. Indeed
$y_2=3(1-r)-3Y$ and $y_3=10(1-r)-15Y+5Z$, so
$$ y_3\ge (5-5/r^3)\delta+5(1-r)(1-2r)Y/r\ge-\delta. $$

For $a\ge4$ set
$$ E_a=\frac{2a-1}{2a}\left(B_a+.175a(a-1)C^{a-2}2^a\right), $$
where
$$ B_a=\begin{cases}
 aC^{2a-2}(1+2(.83+(a-1).34/C)^2)&a\text{ even},\\
 a^2(.006+(1-4/a)C^{2a-2}.35)&a\text{ odd}.
 \end{cases} $$
To verify this, write $Q_a$ for the signed quadratic form defining
$I_a$, and $W=H^a-P^a$. In $2ay_a/(2a-1)$ the terms are $I_a$,
$-Q_a(W)$ and the negative of twice the real pairing of $P^a$
with the nonlinear remainder in $W$. The last term costs at most
$.175a(a-1)C^{a-2}2^a\delta$ by the earlier Taylor argument, using
$\sum_j|1-2j/a|{a\choose j}\le2^a/\sqrt a\le2^{a-1}$
by binomial variance. For even $a$, use
$I_a\le a C^{2a-2}\delta$ and $-Q_a(W)\le2\|W\|_D^2/a$.
The derivative estimate now uses the planar norm of $R$ bounded
by $.34\sqrt\delta$ since its square is at most
$((1-r)/(2+2r)+1/9)\delta$. For odd $a$ discard $-I_a$ and
use $Q_a(W)\le a^2(1-r)^2+(1-4/a)\|W\|_2^2$
with the boundary Hardy norm bounded by
$a C^{a-1}\sqrt{.35\delta}$. These are the displayed bounds.

## Ratios

Use $u=1/19,m=.98,v=u/m,d=.58,b=d((1-v)^{-2}-1)$.
At $r\le.99$ the original triangle induction applies since
$r+d\sqrt\delta((1-u)^{-2}-1)<1$. For $.99\le r<1$ let
$q_j=A_j/A_{j-1}$ in the original recurrence. Its ratios
$d_{jl}\le lu^{l-1}$ imply $|q_j-r|\le b\sqrt\delta$
and $|q_j|>m$ by induction. Let $c_l=d_{jl}/|q_{j-1}\cdots
q_{j-l+1}|$ for $l\le j$ and zero otherwise. Then
$c_l\le lv^{l-1}$ and $c_4\le(4v/3)c_3$ by the consecutive
binomial ratios. Thus $c_3-\kappa c_4\ge0$ and
$$ -c_3 Z-c_4 U\le(8c_3+43c_4)\delta. $$
Replacing each reciprocal ratio by its modulus has phase cost
at most $1.01 b\sqrt\delta/m$ per unit phase factor, by
$|\sin\arg q_i|\le b\sqrt\delta/m$ and $\Re q_i>0$.
Telescope over the $l-1$ factors. In all,
$$
 \Re(q_j-r)/\delta\le 2v(2.25)+3v^2(8)+4v^3(43)
 +\frac{5}{9v}\sum_{l\ge5}v^l\sum_{a\le l}D_{la} E_a
 +\frac{1.01db}m\frac{2v}{(1-v)^3}<.489 .
$$
Here $l/(2l-1)\le5/9$ from five on. Sum the series by taking
$(1+v)\sum E_a(v/(1-v)^2)^a$ and subtracting degrees through four.
From $a=20$ use $E_a\le10a^3 C^{2a-2}$ and a geometric ratio
below $1/2$. Consequently $|q_j|^2\le x+(.978+b^2)\delta<1$.
This proves the claim by multiplication. At $r=1$ the first
area identity gives precisely the stated equality family.

Run python3 -B saturated_signed.py. All numerical bounds use
rational arithmetic. The analysis remains informal, without Lean.
