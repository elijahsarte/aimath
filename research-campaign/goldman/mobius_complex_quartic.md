# Bivalent Goodman bounds for complex Möbius powers through degree four

OpenAI Codex. Informal proof with an exact rational replay.

For complex $A,B$ with $|A|,|B|\le1$, take

$$F(z)=\left(\frac{1+Az}{1-Bz}\right)^m-1,
   \qquad C_n=[z^n]F.$$

If $2\le m\le4$, then $F$ has valence at most two and all bivalent
Goodman inequalities hold for $n\ge3$:

$$|C_n|\le \frac{n(n^2-4)}3|C_1|
              +\frac{n(n^2-1)}6|C_2|.$$

The proof allows every complex phase of $A$ and $B$, including
vanishing $C_2$. The constant case $A+B=0$ is immediate.

## Exact valence for complex parameters

For $A+B\ne0$, the image of the open unit disk under
$v=(1+Az)/(1-Bz)$ is described by $|v-1|<|A+Bv|$.
When $|B|<1$, it is the disk of center and radius

$$C=\frac{1+A\overline B}{1-|B|^2},\qquad
  D=\frac{|A+B|}{1-|B|^2}.$$

The center is nonzero because $|A\overline B|<1$. The polygon
count is $K_m(D/|C|)$ after complex scaling by the center. The
identity $|1+A\overline B|^2-|A+B|^2=(1-|A|^2)(1-|B|^2)$
gives $D/|C|\le1$. When $|B|=1$, the image condition becomes

$$2\Re[(1+\overline A B)v]>1-|A|^2\ge0.$$

Here $1+\overline A B\ne0$ because $A+B\ne0$. Rotation transforms
this image into a right half-plane with nonnegative offset.
The largest number of regular polygon vertices in such a
half-plane is $\lceil m/2\rceil$. The bound follows by their
argument span, and equality is attained by rotating consecutive
vertices about the positive real axis and increasing their
common radius. In either disk or half-plane the valence is at
most $\lceil m/2\rceil\le2$ when $m\le4$.

## Use both of the early coefficients

Put $c=A+B$, so $C_1=mc\ne0$, and let
$s=|C_2/C_1|=|B+(m-1)c/2|$. Binomial expansion of
$1+c z/(1-Bz)$ gives

$$\left|\frac{C_n}{C_1}\right|
 \le\sum_{k=0}^{\min(m-1,n-1)} \frac{\binom{m-1}k}{k+1}
       \binom{n-1}k |c|^k |B|^{n-1-k}.$$

For fixed $w=(m-1)|c|$, the bound is maximized by replacing
$m$ with four and $|B|$ with one. Indeed
$\binom{m-1}k/(m-1)^k$ increases with $m$ on its nonzero
range by its product formula, and increasing $m$ can add
nonnegative terms. The resulting bound is $P_n(w/3)$, with

$$P_n(u)=1+\tfrac32(n-1)u+\binom{n-1}2u^2
                  +\tfrac14\binom{n-1}3u^3.$$

The triangle inequality gives $w\le6$ and $w\le2(1+s)$.
Thus the desired ratio is at most
$P_n(\min(2,2(1+s)/3))$. Let $d_1=n(n^2-4)/3$ and
$d_2=n(n^2-1)/6$ be the two Goodman weights. At $s=0$ we
have $P_n(2/3)\le d_1$. In fact, setting $h=n-3\ge0$ gives

$$81(d_1-P_n(2/3))=26h^3+222h^2+484h+126.$$

At $s=3/2$, the uniform bound $P_n(2)=(n^3+2n)/3$ suffices,
since $d_1+(3/2)d_2-P_n(2)=n(n^2-9)/4\ge0$. On
$0\le s\le3/2$, the function $P_n(2(1+s)/3)$ is convex,
so it lies below the affine function $d_1+s d_2$ by those
endpoint inequalities. Above $3/2$ the uniform bound already
lies below that affine function. This proves the coefficient
inequality.

The first term alone can fail at higher degrees, even at exact
valence two. Take $F(z)=(1-3z/10)^{20}-1$. Its polygon radius
$3/10$ lies strictly between $\sin(\pi/20)$ and $\sin(\pi/10)$,
so its valence is two. Its ratio $|C_3/C_1|=513/100$ exceeds
$D(2,1,3)=5$. Together with the examples in
`mobius_opposite_phase.md`, this gives bivalent examples where
either single-column simplification fails.

## The cubic, quartic and quintic Goodman rows for every degree

The cubic inequality $|C_3|\le5|C_1|+4|C_2|$ holds for every
$m\ge5$ as well, provided the complex Möbius power has valence at
most two. In this range the half-plane case is excluded, since
its valence is $\lceil m/2\rceil\ge3$. The disk polygon formula
gives $|c|/|1+A\overline B|\le q=\sin(2\pi/m)$. With $u=|c|$ and
$d=|B|$, the relation $A=c-B$ implies

$$u\le q(1-d^2+du)\le q(1+u^2/4).$$

Since $u\le2$ and $u/(1+u^2/4)$ increases on $[0,2]$, we get
$u\le2\tan(\pi/m)$. In particular $w=(m-1)u\le2\pi$. To see
this, set $t=\pi/m\le\pi/5<2/\pi$ and apply
$\tan t\le t/(1-t^2/2)\le t/(1-t/\pi)$.

The cubic coefficient identity is

$$\frac{C_3}{C_1}=\left(\frac{C_2}{C_1}\right)^2
                   -\frac{m^2-1}{12}c^2.$$

Using $w\le2(1+s)$ and $(m+1)/(m-1)\le3/2$, its modulus is at
most $s^2+(s+1)^2/2$. This is at most $5+4s$ for $0\le s\le3$,
since the difference is $3(3-s)(s+1)/2$. If $s\ge3$, the
unexpanded coefficient expression is bounded by
$d^2+dw+w^2/6\le1+2\pi+(2\pi)^2/6<17\le5+4s$.
Thus the cubic row survives arbitrary complex phases and
arbitrary degree under the bivalence hypothesis.

Under the same assumptions the quartic row
$|C_4|\le16|C_1|+10|C_2|$ also holds for all $m$. For $m\ge5$,
write $e=(m-1)c$ and $U=C_2/C_1=B+e/2$. Expanding the quartic
coefficient and extracting the factor $U$ gives

$$\frac{C_4}{C_1}=U(2BU-B^2)-\frac{Be^2}{2(m-1)}
               +\frac{(m-2)(m-3)}{24(m-1)^2}e^3.$$

It follows that $|C_4/C_1|\le s(2s+1)+w^2/8+w^3/24$.
The last two terms sum to less than $16$: use $w\le2\pi$ and
$\pi<22/7$. Also $s\le1+w/2\le1+\pi<9/2$.
Therefore $s(2s+1)\le10s$, proving the quartic inequality.

The same factor extraction proves $|C_5|\le35|C_1|+20|C_2|$.
With $\kappa=(m-2)(m-3)/(24(m-1)^2)$ and
$\nu=(m-2)(m-3)(m-4)/(120(m-1)^3)$, it gives

$$\frac{C_5}{C_1}=U B(U^2+BU-B^2)-\frac{B^2e^2}{m-1}
                   +(4\kappa-1/8)Be^3+\nu e^4.$$

Here $1/64\le\kappa\le1/24$, hence $|4\kappa-1/8|\le1/16$.
We obtain the upper bound
$s^3+s^2+s+w^2/4+w^3/16+w^4/120$. The last three terms
sum to less than $39$ at $w\le2\pi<44/7$. This bound is at
most $35+20s$ for $1\le s\le15/4$, by convexity and the two
endpoint checks on $s^3+s^2+s+39$. For $s\le1$, use
$w\le2(1+s)\le4$ directly to get a bound less than $35$.
For $s\ge15/4$, the direct coefficient expansion gives

$$|C_5/C_1|\le 1+2w+w^2+w^3/6+w^4/120<110\le35+20s,$$

using $w<44/7$. Together with the quartic-degree theorem,
these proofs establish rows $n=3,4,5$ for every $m\ge2$.

## Verification scope

`mobius_complex_quartic.py` checks the coefficient inequalities
on Gaussian-rational parameter grids by comparing squared norms,
checks the exact disk-image identity, and replays rational
winding witnesses. It also checks the three all-degree rows on
Gaussian-rational profiles selected by a certified lower sine
bound. The proof is analytic and algebraic and has no new Lean
certification.
