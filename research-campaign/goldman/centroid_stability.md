# Stability and exact extremizers in the fixed-excess family

OpenAI Codex. Informal consequence of [centroid_residues.md](centroid_residues.md).
Fix $d\ge1$, $p>d$, and let $F$ be a nonconstant analytic at most
$p$-valent primitive with $F'=A/(1-z)^{2p+1}$ and $\deg A\le p+d$.
Use the normalization $\sum|W_k|=1$ and definitions of
[centroid_one.md](centroid_one.md), including the polynomial $D_p$
of degree at most $d$ obtained by retaining only $j\le d$ in
$G_k$ when forming $V_p$. Define
$$ \rho_*=\min_{|\omega|=1}\max\left\{
 1-\Re\sum\omega W_k,\ \sum|W_k|a_{d+1},\
 \|\Re(\omega D_p)\|,\ \|\Im(\omega D_p)\|^2\right\}. $$
The norm is maximum coefficient magnitude, independent of the
row. Put $\delta=\min(1,\rho_*)$.

**Gap.** There exist $c_d>0$ and $p_d$ such that simultaneously
for every $p\ge p_d$ and $n>p$,
$$ \sum_k |W_k|\frac{2n(n+p)}{n^2-k^2}
   - \frac{n|C_n|}{\binom{n+p-1}{2p}}\ge c_d\delta/p. $$
For $d\ge2$ the factor $1/p$ has optimal order in this assertion.

**Equality in Goodman.** At such $p$, equality at even one row
is equivalent to equality at all rows. The full list up to scaling
and an additive constant is given by
$$ W_k\ge0,\quad W_k=0\ (k<p-d),\qquad
   U=\sum W_k G_k. $$
In particular the normalized list is a simplex on the last $d+1$
columns.

## Exact zero set

The maximum in the definition vanishes precisely if, after the
common rotation, all inputs align on the nonnegative real axis,
$a_{d+1}=0$ on their support and $D_p=0$. The support restriction
is exactly $k\ge p-d$, so $D_p=V_p$ and the list follows.
Conversely these data give a derivative numerator of degree at
most $p+d$ by the Laurent formula of centroid_one.md. They give
all equalities by the exact transfer there. They are genuinely
at most $p$-valent since each reciprocal primitive is a polynomial
of degree at most $p$ in $u=z/(1-z)^2$, which is injective on the
disk. The prescribed inputs ensure the polynomial is nonconstant.

## Uniformity of the gap

If the gap fails there is a sequence with $p\to\infty$, $\delta>0$
and deficits below $\epsilon_p\delta/p$ with $\epsilon_p\to0^+$.
Concentration applies since the upper bound tends to zero.
Rotate to the output as in centroid_one.md and denote its maximum
there by $\rho=\sigma^2\ge\delta$. For clarity, the output is nonzero
eventually since the budget is at least two. Its phase projection
gives (1) of that note with an additive error of size $o(\rho/p)$.
The limiting inequality (2) there is unchanged. This is the only
use of failure in obtaining the tangent and the recentering in
centroid_cone.md and centroid_residues.md.

For the recentered comparison in centroid_residues.md the phase
projection and the sine-square inequality likewise acquire only
$o(\sigma^2/p)$, so its (3) still holds. In the squared inequality
(6), an output modulus above $B_*-\epsilon_p\delta/p$ gives
$$ (|\mathrm{output}|^2-B_*^2)/(2B_*)\ge-\epsilon_p\delta/p. $$
Thus (6) also holds with precisely the stated little-oh remainder.
Since $L\ge\sigma^2/p$, the limiting contradiction is identical.
This proves the gap, hence the claimed equality classification.

## Perturbations showing sharp order

For $p\to\infty$ set $a=p^{-2}$ and
$$ H(z)=1+i a z-a^2z^2/2-3a^2z/p,\qquad
 F(z)=u^p H(z)/p. $$
Then $W_p=1$ is the only nonzero input and the numerator degree
is at most $p+2$. To check valence set
$$ g(s)=u\exp((\log H(z)-\log H(1))/p),\quad z=(s-1)/(s+1). $$
This is univalent on the right half-plane for large $p$. Indeed,
with $b=a/p$, on a fixed disk slightly larger than the unit disk,
$$ \exp((\log H(z)-\log H(1))/p)
 =1+i b(z-1)-b^2(3(z-1)+(z-1)^2/2)+O(a^3/p). $$
The analytic remainder vanishes at one, so dividing by $z-1$
or differentiating preserves the bound on the unit disk. Passing
to $2g'$ applies the operator $Lh=sh+zh'$ to this expression.
Using $L(z-1)=-1$ and $L((z-1)^2)=(z-1)^2$ gives
$$ 2g'=s-i b+b^2(3-(z-1)^2/2)+o(b^2). $$
Its real part is strictly positive since $|z-1|<2$, and integration
on a straight segment proves injectivity. Hence $F$ is at most
$p$-valent.

Here $D_p=(1+z)(H-1)/z+(1-z)H'/p$, giving $\delta\asymp a^2$.
For the upper bound use rotation one. For the lower bound its
constant coefficient has modulus at least $a$, and for every
rotation either the real or imaginary part has magnitude at
least $a/\sqrt2$.

Take $n=2p$. Write $r=p/(3p-1)$, $v=r(p-1)/(3p-2)$. The deficit
is exactly
$$ 4(1-|1+i a r-a^2 v/2-3a^2 r/p|)
 =4a^2(3r/p+(v-r^2)/2)+O(a^4). $$
Since $v-r^2=-r(1-r)/(3p-2)$, this is asymptotic to
$104a^2/(27p)$. A uniform bound with $\delta$ times any factor
of larger order would fail.

Run python3 -B centroid_stability.py for finite rational checks of
the extremizers and sharpness sequence. No formal verification.
