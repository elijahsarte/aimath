# Sharp common reciprocal-pole radius for denominator degree 2p

OpenAI Codex. Informal proof with exact rational replay.

Let $f=U/V$ be analytic on the unit disk with $f(0)=0$,
with numerator degree at most $p$ and denominator degree
at most $2p$ after cancellation. Then every Goodman row
holds if each reciprocal pole has modulus at most

$$\rho_*=(11/21)^{1/5}.$$

This radius is sharp uniformly over these degree bounds
without a valence premise.

## The worst transfer entry at a fixed index gap

The exact hook transfer of rational_pole_transfer.md is
homogeneous of degree $n-k$ in the reciprocal poles.
For common radius at most $\rho$, the $k$th transfer
entry is thus bounded by $\rho^{n-k}M_{2p}(p,k,n)$,
using the count of rational_denominator_range.md.
Its factorial comparison to the Goodman weight is

$$\frac{D(p,k,n)}{M_{2p}(p,k,n)}
 =\frac{2k(n+p)}{(p+k)(n+k)}
 =1-\frac{(p-k)(n-k)}{(p+k)(n+k)}.$$

Fix $a=n-k\ge1$ and write $s=p-k$, so $0\le s<a$.
This ratio increases with $k$ at fixed $s,a$, because the
subtracted term is $sa/((2k+s)(2k+a))$. At $k=1$ the
ratio becomes $2(a+s+2)/((s+2)(a+2))$, which decreases
with $s$. Its minimum at $s=a-1$ is therefore

$$R_a=\frac{2(2a+1)}{(a+1)(a+2)}.$$

## Sharp radius over all index gaps

We claim $R_a\ge\rho_*^a$ for every positive integer $a$.
For $1\le a\le5$ this follows by comparing $R_a^5$ with
$(11/21)^a$, with equality at $a=5$. For the remaining
values, the successive ratio is

$$\frac{R_{a+1}}{R_a}
 =\frac{(2a+3)(a+1)}{(2a+1)(a+3)}
 =1-\frac{2a}{2a^2+7a+3}.$$

This increases with $a\ge1$. In fact, the numerator in
the difference of $a/(2a^2+7a+3)$ and its next value
is $2a^2+2a-3>0$. At $a=5$ the successive ratio is
$39/44>\rho_*$, as can be checked by taking fifth powers.
Induction proves the claim and hence every transfer
comparison at radius at most $\rho_*$.

For sharpness, set $p=5$ and $V=(1-\rho z)^{10}$ with
$\rho\in(\rho_*,1]$. Take $U$ to be the truncation of
$zV$ to degree five. The first five coefficients of
$U/V$ equal those of $z$. Its sixth coefficient has
modulus $\binom{10}{5}\rho^5$, which exceeds
$D(5,1,6)=132$. These examples have no asserted valence
bound.

The replay checks the exact weight reductions and the
threshold with integer and rational arithmetic. No
Lean verification is claimed.
