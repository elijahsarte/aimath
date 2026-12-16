# Trivalent complex Möbius powers of degree at least 24

OpenAI Codex. Informal proof with a whole-interval exact certificate.

Let $m\ge24$, $|A|,|B|\le1$, and suppose

$$F(z)=\left(\frac{1+Az}{1-Bz}\right)^m-1=\sum_{n\ge1}C_nz^n$$

has valence at most three in the open unit disk. Then every
trivalent Goodman row holds. The fourth-row proof also applies
to all degrees $2\le m<24$. The remaining rows of order at least
five for $m\ge24$ follow from a univariate exact interval
certificate and the signed majorant.

Rotate to $B=b\ge0$ and put $c=A+B$, $e=(m-1)c$, $w=|e|$,
$q=\sin(3\pi/m)$, and $s=|C_2/C_1|=|b+e/2|$. We may assume
$C_1\ne0$. The polygon criterion gives $b<1$ and

$$w\le(m-1)q\frac{1-b^2}{1-qb}\le W(b),\qquad
W(b)=\frac{66}{7}\frac{1-b^2}{1-(2/5)b}.$$

Indeed $(m-1)q<3\pi<66/7$ and $q<2/5$ for $m\ge24$.
We also have $w\le3\pi$. The trigonometric bound in
`mobius_higher_majorant.md` gives $w\le2(m-1)\tan t$ for
$t=3\pi/(2m)$. Here $t^2/2\le1/m$ because $m\ge24$, so the
inequalities $\sin t\le t$, $\cos t\ge1-t^2/2$ yield
$\tan t\le t/(1-1/m)$.

## Coefficient orders at least five

Let $Z_n$ denote the positive majorant. The uniform proof in
`mobius_higher_majorant.md` gives $|C_n|\le D(3,3,n)Z_3$.
At $n=5$, the ratios $D(3,1,5)/D(3,3,5)$ and
$D(3,2,5)/D(3,3,5)$ are $10/3$ and $64/21$, respectively, and
both ratios increase with $n$. It suffices to show

$$\frac{Z_3-|C_3|}{|C_1|}\le\frac{10}{3}+\frac{64}{21}s.$$

By the root-factor argument in `mobius_phase_reduction.md`, for
fixed $b,w$ the left side can only increase and $s$ can only
decrease if we replace $e$ by $-w$. This comparison remains valid
when the comparison phase itself is outside the valence domain.
Put $\alpha=(m-2)/(6(m-1))\le1/6$. The new phase loss is

$$b^2+bw+\alpha w^2-|b^2-bw+\alpha w^2|
 =\min(2bw,2b^2+2\alpha w^2).$$

If $w\le2b$, this is at most $(10/3)b^2\le10/3$.
If $w\ge2b$, it remains to show $\min(L_1,L_2)\le0$, where

$$\begin{aligned}
L_1(b,w)&=(2b-32/21)w+(64/21)b-10/3,\\
L_2(b,w)&=2b^2+w^2/3-(32/21)w+(64/21)b-10/3.
\end{aligned}$$

For $b\le16/21$, $L_1$ decreases with $w$ and
$L_1(b,2b)=4b^2-10/3<0$. For $b\ge16/21$, $L_1$ increases with
$w$ and $L_2$ is convex in $w$, with $L_2(b,2b)\le0$.
It therefore suffices on each interval $[l,h]$ of $b$ to certify
one of the three conditions

$$W_*\le2l,\quad L_1(h,W_*)\le0,\quad L_2(h,W_*)\le0,$$

where $W_*=(66/7)(1-l^2)/(1-(2/5)h)$ bounds $W(b)$ throughout.
For the latter two conditions, both functions at fixed $W_*$
increase with $b$ on the interval. The exact rational certificate
in `mobius_trivalent_large.py` covers the entire interval
$[16/21,1]$ in nine leaves, with maximum bisection depth five.
Thus the desired phase-loss bound holds at every feasible point.

## The fourth row

Write $U=C_2/C_1=B+e/2$ and
$\kappa=(m-2)(m-3)/(24(m-1)^2)$. The coefficient identities give

$$\frac{C_4}{C_1}=U\frac{C_3}{C_1}+(2\alpha-1/2)Be^2
                                      +(\kappa-\alpha/2)e^3.$$

For every $m\ge7$ we have $w\le10$. For $m\ge8$ the polygon
bound $w\le2(m-1)\tan(3\pi/(2m))$ and the sine and cosine
estimates give

$$w\le\frac{(66/7)m(m-1)}{m^2-(9/8)(22/7)^2}\le10.$$

The last comparison reduces to a quadratic with positive leading
and linear coefficients, verified at $m=8$. For $m=7$, set
$t_0=33/49>3\pi/14$. Sine has the increasing upper polynomial
$t-t^3/6+t^5/120$ on this interval, and cosine is at least
$1-t^2/2$. Their ratio at $t_0$ is less than $5/6$, giving
$w\le12\tan(3\pi/14)<10$. For $2\le m\le6$ we simply use
$w\le2(m-1)\le10$. Thus $s\le1+w/2\le6$ in every degree,
and the leading term of the factorization contributes at most
$6|C_3|$ after multiplying by $|C_1|$.

The residual magnitude is at most $E_m(w)=a_mw^2+d_mw^3$,
where $a_m=1/6+1/(3(m-1))$ and
$d_m=(m-2)(m+1)/(24(m-1)^2)$. For $m\ge7$ these are bounded
by $2/9$ and $5/108$. For the latter comparison use that
$1+1/x-2/x^2$ decreases when $x\ge6$, then evaluate at $x=6$.
The uniform residual bound at $w=10$ is less than $70$.
Consequently $E_m(w)\le14+14s$ if $s\ge4$. For $s\le4$,
substitute $w\le2(1+s)$ and use convexity between $s=0$ and
$s=4$. For $2\le m\le6$, the same argument with each exact
pair $(a_m,d_m)$ uses thresholds $0,0,1/2,2,4$, respectively,
and uniform caps $w\le2(m-1)$. All scalar endpoint checks are
in the exact replay. This proves
$|C_4|\le14|C_1|+14|C_2|+6|C_3|$ in every degree.

The exact Python replay also verifies the fourth-coefficient
identity and the inequality on 60 Gaussian-rational profiles.
There is no new Lean verification. Rows of order at least five
at degrees below 24 remain a separate case.
