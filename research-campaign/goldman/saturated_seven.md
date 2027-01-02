# A near-equality region for the seventh coefficient at valence three

OpenAI Codex. Informal partial result for analytic at most three-valent
$F=z^3+O(z^4)$ on the disk. Set $x=|[z^4]F/6|^2$, $\delta=1-x$.
Then $|[z^7]F|\le126$ for $x\le.85$ or $\delta\le1/3600$, with
equality just for a rotated Koebe cube. The intermediate band is open.

Use [saturated_quartic.md](saturated_quartic.md) with $L=7$, $A=42$.
The triangle estimate suffices when $x\le.85$ since
$$ (42(1+x)-7/3)^2(1-x)>56^2x^2/3+196x/5+4/7 $$
by the endpoint minimum on the left and monotonicity on the right.
As before $\delta=0$ forces the equality family. Below suppose
$0<\delta\le1/3600$. Use the same notation $r=\sqrt x$,
$R=\sum_{k\ge2} b_k z^k$, $y=b_2$, $d=b_3-2ry$, $f=b_3-3ry$,
$H=1-rz+R$. Set
$$ b=3(h-3)/2,\qquad q=w^2/(4b),\qquad
 L_j=b_j-2rb_{j-1}+xb_{j-2}. $$

## Transfer at the limiting multiplier

In [saturated_five.md](saturated_five.md) replace $b_j^*$ by
$(j-3/2)/j^2$. The required Young coefficient for $v$ is now
$2(1-2/j)(1-3/(2j))$. Retain the omitted degree-three term of
$HE$, exactly $4[z^4]H^3/3$ since $H(0)=1$. The decreasing-weight
argument gives
$$ T_4/2\le3T_3-10|[z^4]H^3/3|^2+
 \sum_{j\ge4} B_j |[z^j]RS|^2,\quad
 B_j=8(1-2/(j+1))(1-3/(2(j+1))). $$
Here $S=-r(1-rz)^2+2yz+3dz^2$.

Use the common norm of [saturated_cross.md](saturated_cross.md).
For $T_3$ the exact correction to the derivative weight gives
$$ -(h-3)T_3=-4b\|K+rR^2\|^2+
 16b|y|^2/3+9b|d|^2+
 \sum_{j\ge4}4b(1/2+1/(j+1))|[z^j]H^3/3|^2. $$
Combined with the retained negative term the last weights lie
in $[0,20]$, bounded by 11 at four. For $T_2$ keep the exact
weight surplus through eleven, thus subtract
$\sum_{j=3}^{11}4w|[z^j]H^2/2|^2/(j+1)$ from the upper charge
on $wT_2$. In the pointwise comparison use
$$ w|J|^2-b|K+rR^2|^2\le q|R'|^2+wx|R|^2+w|R'||R^2|. $$
This follows from the mixed product in saturated_cross.md by
the triangle inequality. The radial charge is bounded by $2qI_1$
because $3h-9=2b$.

## Linear terms and errors

Write $U_0,V_0$ for $U,V$ without the $y^2$ terms. Linearize
the $H^2/2,H^3/3,RS$ coefficients at the indicated degrees as
$b_j-rb_{j-1},L_j,-rL_j$ respectively. The latter two squared
linear terms have combined weight at most $359/25$ at four,
and at most $23+2/(j+1)+24/(j+1)^2\le24$ from five on.

All errors together cost less than $300\delta^{3/2}$. Indeed
the mixed $R^2$ term contributes at most $220/\sqrt{60}$ in
these units by the weighted convolution estimate of saturated_cross.md.
In the ordinary Hardy norm $\|R^2\|_2^2\le\delta^2/6$ by the same
argument since $(n-3)/(3(2n-5))\le1/6$. Also $|R|\le4.2$ and
$\|R\|_2\le\sqrt{\delta/3}$. The following bounds use these facts,
Cauchy–Schwarz and $2|y|+3|d|\le\sqrt{(4/3+9(1/5+4/3))\delta}$.

| quantity | linear norm / $\sqrt\delta$ | remainder norm / $\delta$ | weight cap |
|---|---:|---:|---:|
| $U$ | 33 | 7/3 | 1/42 |
| $V$ | 9 | 2 | 1/2 |
| $H^2/2$ from degree three | 1.155 | .21 | 44 |
| $H^3/3$ from degree four | 2.31 | 1.4 | 20 |
| $RS$ from degree four | 2.31 | 2.25 | 8 |

For example the cubic remainder is $(1-rz)R^2+R^3/3$.
The squared norm error per unit weight for entries $a,c$ is
at most $2ac+c^2/60$ in the same units. Hence $5\delta$ suffices.

## Exact matrix certificate

After the loss identity it suffices to prove positivity of
$$\begin{aligned}
 &\sum_{k\ge2}\left((D-5)(2k-1)-4qk^2/(k+1)-4wx/(k+2)\right)|b_k|^2\\
 &+(4w/3-16b/3+3h-20x^2)|y|^2+9(h-b)|d|^2-4|f|^2
 -|U_0|^2/42-|V_0|^2/2\\
 &+\sum_{j=3}^{11}4w|b_j-rb_{j-1}|^2/(j+1)
 -(359/25)|L_4|^2-24\sum_{j\ge5}|L_j|^2
\end{aligned}$$
for nonzero sequences. Indeed $D-5>2q+17$ also absorbs the
radial loss strictly when $I_1>0$. For $j\ge12$ use
$|L_j|^2\le4(|b_j|^2+2|b_{j-1}|^2+|b_{j-2}|^2)$.
This charges 96 and 288 at indices ten and eleven, and 384
thereafter, absorbed since $q>w$ and $17(2k-1)>384$ at $k\ge12$.

Run python3 -B saturated_seven.py. For the remaining ten variables
multiply by $b$ and put $r=.92+.08s/(1+s)$. Each coefficient matrix
after multiplying by $(1+s)^8$ is positive definite by exact rational
elimination. All nine matrices and 21 scalar coefficients pass.
No Lean verification.
