# A uniform linear window for saturated analytic functions

OpenAI Codex. Informal theorem under the hypotheses of
[saturated_second.md](saturated_second.md). For every $p\ge2$ and
every analytic at most $p$-valent $F(z)=z^p+O(z^{p+1})$, one has
$$ |[z^{p+j}]F|\le \binom{2p+j-1}j
 \qquad (j\ge1,\quad 39(j-1)\le 2p-1). $$
Each inequality is strict outside the Koebe powers. In particular
this includes the whole range $1\le j\le 1+p/20$.
There is no hypothesis on the next Taylor coefficient or the
rest of the series. The second row also holds for the small $p$
omitted from that window by saturated_second.md.

Retain $H=1+\sum_{l\ge1}b_lz^l$, $F=z^p H^{-2p}$ and choose
the rotation so $b_1=-r$, $0\le r\le1$. Write $\delta=1-r^2$.
For all $l\ge2$, $|b_l|\le\sqrt{\delta/3}$ by (1) there.
The case $\delta=0$ is already settled. Our main additional bound
for $r\ge .99$ is
$$ \sum_{l\ge2}l\,|\Re b_l|v^{l-1}<.42\delta,
 \qquad v=1/38. \tag{1} $$

## Recovering real coefficients from radial moments

Use $P=1-z$, $R=H-P$, $C=17/8>\sqrt{9/2}$. For functions with
zero constant term put $\|h\|_D^2=\sum j|h_j|^2$ and denote
the boundary Hardy norm by $\|h\|_2$. For $r\ge.99$,
$$ \|R\|_D^2\le ((1-r)/(1+r)+2/3)\delta <.83^2\delta,
 \quad \|R\|_2^2\le ((1-r)/(1+r)+1/3)\delta < .59^2\delta. $$
By the support restriction for the radial area deficits
$I_a$ of saturated_second.md, at every positive integer $a$
$$ 0\le I_a=\sum_{j\ge0}(1-2j/a)|[z^j]H^a|^2
 \le a C^{2a-2}\delta. $$
The comparison is pointwise in the integral expression before taking
limits, and the coefficient series is absolutely convergent since
$H$ is bounded with square integrable derivative. At $P$ the same
quadratic expression for $P^a$ vanishes by binomial symmetry.

Set $x_l=(-1)^{l-1}(2l-1)\Re R_l$ and
$$ y_a=\sum_{l=1}^a\binom{2a-1}{a-l}x_l. $$
The linearization of $I_a$ at $P$ equals $2a y_a/(2a-1)$.
Indeed the multiplier of $\Re R_l$ is
$$ 2(-1)^l\sum_{j=l}^a(a-2j)\binom aj\binom{a-1}{j-l}
 =\frac{2a}{2a-1}(-1)^{l-1}(2l-1)\binom{2a-1}{a-l}. $$
This is Vandermonde's identity and its version after replacing
$j\binom aj$ by $a\binom{a-1}{j-1}$.

We have $|y_a|\le E_a\delta$. Take $E_1=.51$ since $R_1=1-r$.
At $a=2$ use $E_2=3(.51+2.5)$, as (3) in saturated_second.md
implies
$$ -(23/2-1-r^2)\delta\le 4r^2\Re b_2\le (1+r^2)\delta. $$
For $a\ge3$ define $w_a=\max(1-2/a,2/a)$ and
$$ E_a=\frac{2a-1}{2a}\left[
 aC^{2a-2}+w_a a^2 C^{2a-2}(.83+(a-1).59/C)^2
       +.35a(a-1)C^{a-2}2^a\right]. $$
The first term covers $I_a$. To bound the quadratic expression on
$H^a-P^a$, use $|1-2j/a|\le w_a j$ for $j\ge1$. The derivative
difference is $a(H^{a-1}R'+(H^{a-1}-P^{a-1})P')$, hence the
Dirichlet norm is bounded by
$aC^{a-1}(\|R\|_D+(a-1)\|R\|_2/C)$ by planar integration.
The remaining cross term pairs $P^a$ with
$H^a-P^a-aP^{a-1}R$. Each coefficient of the latter is at most
$\binom a2 C^{a-2}\|R\|_2^2$ in modulus by Taylor's formula
along the line from $P$ to $H$ and circular integration. Use
$.59^2<.35$ and the sum $2^a$ of absolute coefficients of $P^a$,
with the weights at indices $j\le a$ bounded by one.

## Triangular inversion

As formal series
$$ \sum_{l\ge1}x_l u^l=(1-u)\sum_{a\ge1}y_a
       \left(\frac u{(1+u)^2}\right)^a. $$
Indeed in the reverse direction the coefficient of degree $a$
in $\sum_l x_l u^l/(1-u)$ as a series in $z=u/(1+u)^2$ is
a formal residue. Substitute $dz/z=(1-u)du/(u(1+u))$,
giving $[u^a](1+u)^{2a-1}\sum_l x_l u^l=y_a$.
Absolute coefficient comparison and $l/(2l-1)\le2/3$ for
$l\ge2$ now give (1), since for $s=v/(1-v)^2$,
$$ \frac{2}{3v}\left((1+v)\sum_{a\ge1}E_a s^a-E_1v\right)
 < .414. $$
The subtracted term removes just the degree-one contribution of
the majorant series. The exact calculation in saturated_window.py
bounds the tail starting at 8 by $4E_8s^8/3$. Indeed the ratio
of successive terms there is at most $sC^2(8/7)^5<1/4$.
Each of the linear factors of the second summand, its weight
$w_a$, and the outside prefactor increases by a factor at most
$8/7$, using at most five such factors with multiplicity. The
other two summands have smaller ratio bounds.

## Normalized coefficient recurrence

Let $A_j=[z^j]H^{-2p}/B_j$, $B_j=\binom{2p+j-1}j$. Comparing
coefficients after differentiating gives
$$ A_j=r A_{j-1}-\sum_{l=2}^j d_{jl} b_l A_{j-l},\qquad
 d_{jl}=\frac{(2pl+j-l)B_{j-l}}{jB_j}\le l u^{l-1},\quad u=1/40. $$
The inequality follows by bounding the first factor after extracting
$B_{j-1}$ by $l$, and the remaining $l-1$ ratios by
$(j-1)/(2p+j-2)\le u$ in the stated range. If $r\le.99$,
induction gives strictness since
$$ r+.58\sqrt\delta((1-u)^{-2}-1)<1. $$
Here $.58>1/\sqrt3$ and $(1-r)/(1+r)\ge.01/1.99$.

For $r\ge.99$ proceed by induction on $q_j=A_j/A_{j-1}$.
Assume $|q_i|\ge m=.95$ at earlier indices. Dividing the recurrence,
the multiplier of $b_l$ becomes $d_{jl}/(q_{j-1}\cdots q_{j-l+1})$,
of modulus at most $l v^{l-1}$ since $v=u/m$. Thus
$$ |q_j-r|\le b\sqrt\delta,\qquad
 b=.58((1-v)^{-2}-1)<1/30. $$
In particular $|q_j|>m$, including the base $q_1=r$.
For each reciprocal product the absolute sine of its phase is
at most $(l-1)b\sqrt\delta/m$, by adding the absolute sines.
Using (1) for the real parts of the $b_l$ gives
$$ |\Re(q_j-r)|\le
 \left(.42+.58\frac bm\frac{2v}{(1-v)^3}\right)\delta<.43\delta. $$
Consequently $|q_j|^2\le r^2+(.86+b^2)\delta<1$.
Multiplying these ratios proves the theorem.

Run python3 -B saturated_window.py for exact rational checks of
the constants and finite identities. The analytic proof is informal.
