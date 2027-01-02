# Goodman inequalities for real powers of complex Möbius maps

OpenAI Codex. Informal analytic proof using the exact finite certificates in
[phase descent](mobius_phase_descent.md).

Let $p\ge17$ be integral, $0<m\le2p$ **real**, $|A|,|B|\le1$, and set

$$F_m(z)=T(z)^m-1=\sum_{j\ge1} C_j z^j,\qquad T(z)=(1+Az)/(1-Bz).$$

Use the analytic logarithm zero at the origin. Then **every** Goodman
row $n>p$ holds. This includes nonrational powers such as $m=2p-1/3$.
The nonconstant Möbius image is a disk or half-plane avoiding zero, so
its argument spans an open interval of length at most $\pi$. Distinct
points over one value of the power must have equal modulus and arguments
spaced by multiples of $2\pi/m$. Thus the valence is at most $p$.
The constant case is immediate.

Rotate so $B=b\ge0$ and write $A+b=u\zeta$, $u>0$, $|\zeta|=1$.
With the weights $W_s$ of the phase descent note, define
$S=\sum_{k=1}^p W_{p-k}|C_k|$ and $D_n=\binom{n+p-1}{2p-1}$.
Since the ratios $D(p,k,n)/D_n$ are nondecreasing in $n>p$, the
target follows from $|C_n|\le D_n S$.

## Enlarge the pole to keep fractional powers positive

Set $v=\max(b,u/2)\le1$ and
$U(z)=1+uz/(1-vz)$. For $t\ge0$ let $Z_j(t)=[z^j]U^t$.
The coefficient of $z^j$ in $\log U$ for $j\ge1$ is
$(v^j-(v-u)^j)/j\ge0$. Consequently $Z_j(t)$ is nonnegative and
nondecreasing in $t$. The exact identity

$$T\left(\frac{\bar\zeta z}{1-(v-b\bar\zeta)z}\right)=U(z)$$

works for the normalized analytic powers near zero. Write
$R=|v-b\bar\zeta|\le2$. Thus
$Z_j(m)\le\sum_{k=1}^j\binom{j-1}{k-1} R^{j-k}|C_k|$ for $j\ge1$.

We claim $Z_p(m)\le S$. If $v>b$, then
$R=|(u\zeta-b)/2-b/2|\le1$. The termwise comparison in
[phase transfer](mobius_phase_transfer.md) applies. Otherwise $v=b$,
and the phase descent argument applies with these two details checked.

* The differentiated recurrence holds for real exponents, and $mu\le4p$.
  All phase-sensitive length bounds use only the $m\le2p$ case.
* In its direct test, put $M=\lceil m\rceil$. Then $Z_p(m)\le Z_p(M)$.
  Expand the integer power in $uz/(1-bz)$. Since
  $\binom M{j+1}\le M(M-1)^j/(j+1)!$, dividing by $mu$ would
  introduce an unwanted $M/m$. Instead, $Z_p(t)/t$ is nondecreasing
  for positive $t$ by the exponential expansion with positive logarithm.
  Thus $Z_p(m)/(mu)\le Z_p(M)/(Mu)$, and $(M-1)u\le mu$ gives
  precisely the direct bound used in the finite and infinite ranges.

We also have $\sum_{j=1}^{p-1} Z_j(m)\le4S$.
Indeed the coefficient at $|C_k|$ with $k<p$ in the composition
bound summed over these $j$ is at most
$2\binom{p-2}{k-1}2^{p-1-k}$, by geometric summation backwards.
For $s=p-k$ the ratio of the last term before doubling to $W_s$ is at most

$$\frac{s(s+1)}{2(p-1)(1+s(s-1)/(4p))}\le2.$$

Here we used the product
$\binom{2p}s/(2^s\binom p s)=\prod_{i<s}(1+i/(2(p-i)))$
and $(2p+1+s(2p-s))/(2p+1)\le1+s$. The last inequality follows from
$2s+s(s-1)/p\le4(p-1)$.

## Save one unit of denominator order

Write $m=d+h$ with $d=\lceil m\rceil-1\le 2p-1$ and $0<h\le1$.
Put $z_j=Z_j(d)$. By the integer binomial expansion in $uz/(1-bz)$
and $v\ge b$, $|[z^j]T^d|\le z_j$.
We need the two bounds

$$z_{p+1}\le5z_p,\qquad
(j+1-p)z_{j+1}\le(j+p-1)z_j\quad(j\ge p).$$

Both are immediate for $d=0$. For $d\ge1$ and $u\ge v$, the
positive numerator parameter $u-v$ lies in $[0,1]$ by $u\le1+b$.
The ratio $z_{j+1}/z_j$ is maximal at parameters $(1,1)$ by the
coordinatewise monotonicity in [Möbius powers](mobius_polygon.md).
At $(1,1)$ the numerator mean degree is $d/2\le p$, so the
[binomial comparison](cayley_positive.md) gives the ratio bound
$(j+d-p)/(j+1-p)$ for $d\ge2$. For $d=1$ the ratio at $(1,1)$ is 1.
For the first step the differentiated recurrence at $(1,1)$ gives
$(p+1)z_{p+1}=2d z_p+(p-1)z_{p-1}$ there, and $z_{p-1}\le z_p$
by the binomial expansion, giving the bound 5.

For $0<u<v$, the ratio at fixed $v$ is increasing with $u$.
In the expansion
$z_j=\sum_{i=1}^{\min(d,j)}\binom di u^i v^{j-i}\binom{j-1}{i-1}$
the level $j+1$ to level $j$ term ratios on the shared support are
$v j/(j+1-i)$, increasing in $i$. Any extra term has the largest index.
Cross-multiplying the two ratios at different $u$ and pairing indices
therefore gives the stated monotonicity. At $u=v$ the ratio is
$v(j+d)/(j+1)\le(j+p-1)/(j+1-p)$, and at $j=p$ it is below 3.

Consequently with $H_j=\binom{j+p-2}{2p-2}$ we get
$z_j\le 5S H_j/(2p-1)$ for $j\ge p+1$ by iteration from the first step,
since $H_{p+1}=2p-1$ and $z_p\le Z_p(m)\le S$.

## Convolve the fractional part

The derivative of $T^h$ is
$h(A+b)(1+Az)^{-(1-h)}(1-bz)^{-(1+h)}$.
Its absolute coefficient majorant is $hu(1-z)^{-2}$, hence every
positive-degree coefficient of $T^h$ has modulus at most $hu\le2$.
It follows for $n>p$ that

$$|C_n|\le z_n+hu\sum_{j=0}^{n-1} z_j
\le 11 S+\frac{5S}{2p-1}\left(H_n+2\sum_{j=p+1}^{n-1}H_j\right).$$

Here $hu\le |C_1|\le S$ uses $W_{p-1}\ge1$ from the termwise bound,
and $\sum_{j=1}^p z_j\le5S$.
The hockey-stick identity gives $\sum_{j=p}^{n}H_j=D_n$, and
$D_n\ge2p$. Thus

$$|C_n|\le D_n S\left(\frac{11}{2p}+\frac{10}{2p-1}\right)<D_n S.$$

## Verification scope

Run `nice -n 15 python3 -B -X utf8 mobius_real_exponents.py` here.
The replay exited 0 on 3,300 Gaussian-rational coefficient controls and
4,830 lower-weight controls. These examples audit intermediate identities
and inequalities. The proof uses the general arguments above and the
separate exact phase descent replay. There is no Lean certification of
this extension. The unrestricted Goodman question remains open.
