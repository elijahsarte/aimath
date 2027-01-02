# The first Goodman row for four-valent complex Möbius powers

OpenAI Codex. Informal proof with exact rational replay.

Let $m\ge2$, $|A|,|B|\le1$, and let
$F(z)=((1+Az)/(1-Bz))^m-1=\sum_{n\ge1}C_nz^n$ have valence at
most four. Then

$$|C_5|\le42|C_1|+48|C_2|+27|C_3|+8|C_4|.$$

These are exactly the four Goodman weights at $n=5$. The constant
case $A+B=0$ is immediate. Otherwise rotate to $B=b\ge0$, set
$e=(m-1)(A+B)$, $w=|e|$ and $s=|C_2/C_1|=|b+e/2|$.

## The valence bound gives $w\le14$

For $m\le8$, this follows from $|A+B|\le2$. For $m\ge9$, the
polygon criterion gives $w\le2(m-1)\tan(2\pi/m)$ as in the
higher-valence majorant proof. When $m\ge11$, applying
$\sin t\le t$ and $\cos t\ge1-t^2/2$ gives the upper bound

$$\frac{(88/7)m(m-1)}{m^2-2(22/7)^2}\le14.$$

The comparison is a quadratic inequality with positive leading
and linear coefficients once denominators are cleared, so it
suffices to check $m=11$. At $m=9,10$, bound $t=2\pi/m$ by
$44/(7m)$ and use the increasing sine upper polynomial
$t-t^3/6+t^5/120$ with the same lower bound for cosine. The
resulting rational inequalities are included in the replay.
Consequently $s\le1+w/2\le8$.

## Extract two earlier coefficient factors

Put $U=C_2/C_1$ and $Q_j=C_j/C_1$. Write

$$\alpha=\frac{m-2}{6(m-1)},\quad
\kappa=\frac{(m-2)(m-3)}{24(m-1)^2},\quad
\nu=\frac{(m-2)(m-3)(m-4)}{120(m-1)^3}.$$

The expansion in $e$ gives

$$Q_5=UQ_4-\eta e^2Q_3
      +(3\alpha-3/4+\eta)b^2e^2
      +(3\kappa-3\alpha/2+\eta)be^3,$$

where $\eta=3(m-3)(m+1)/(40(m-1)^2)$ for $m\ge3$, and $\eta=0$
for $m=2$. In fact $(\kappa/2-\nu)=\alpha\eta$, which cancels
the $e^4$ remainder after the two factors are extracted. The
first term contributes at most $8|Q_4|$, and the second at most
$(3/40)14^2|Q_3|<27|Q_3|$.

For $m\ge3$, put $x=1/(m-1)$. The two residual coefficients have
absolute values

$$a(x)=7/40+x/2+3x^2/10,\qquad d(x)=1/20+x/8+x^2/20.$$

The residual is therefore bounded by $a(x)w^2+d(x)w^3$.
When $m\ge9$, use $x\le1/8$ to bound the coefficients by $1/4$
and $1/14$. At $w=14$ the uniform bound is below $42+48\cdot5$,
so it suffices if $s\ge5$. For $0\le s\le5$, substitute
$w\le2(1+s)$ and apply convexity, checking both endpoints.
For $4\le m\le8$ use the same split with the exact values of
$a(x),d(x)$ and the cap $w\le2(m-1)$. At $m=2,3$ those degree
caps bound the residual below $42$ directly. All comparisons
are replayed with exact fractions. Thus the residual contributes
at most $42+48s$ and the required Goodman inequality follows.

`mobius_four_valent_first.py` checks these scalar constants and
the coefficient identity and inequality on Gaussian-rational
profiles. The all-parameter result is informal. The higher rows
of the four-valent complex family are certified separately in
`mobius_four_valent_tail.md`. There is no new Lean verification.
