# Opposite-phase Möbius powers and vanishing Goodman terms

OpenAI Codex. Informal proof with exact finite replay.

For $p\ge1$, $2\le m\le2p$ and $0\le b\le a\le1$ let

$$F(z)=\left(\frac{1-az}{1-bz}\right)^m-1,
  \qquad C_n=[z^n]F.$$

Every coefficient of order $n>p$ satisfies
$|C_n|\le D(p,1,n)|C_1|$, so the first Goodman term suffices.
For every $p\ge2$ there are $p-1$ distinct parameters $b\in(0,1)$
with $m=2p$ and $a=1$ for which $F$ has exact valence $p$,
$C_p=0$, and some coefficient of order greater than $p$ is
nonzero. Hence the $p$th-term bound from the nonnegative parameter
family cannot extend to arbitrary phases.

## Coefficient estimate

The case $a=b$ gives the zero function. Otherwise set $t=b/a$
and change variables from $z$ to $az$. Let $B_n^{(m)}(t)$ be the
$n$th coefficient after scaling to $a=1$, so $C_n=a^n B_n^{(m)}(t)$.
Expanding the identity $(1-z)/(1-tz)=1+(t-1)z/(1-tz)$ yields

$$B_n^{(m)}(t)=(t-1)\sum_{j=0}^{\min(m,n)-1}
    \binom m{j+1}\binom{n-1}j(t-1)^jt^{n-1-j}.$$

For $n\le m$, divide by $B_1^{(m)}(t)=m(t-1)$, then bound the
polynomial by the largest absolute coefficient in the degree-$n-1$
Bernstein basis on $[0,1]$. The absolute coefficient at $j$ is
$\binom m{j+1}/m$. For $n>m$, the identity

$$B_n^{(m)}(t)=\frac m n t^{n-m}B_m^{(n)}(t)$$

follows by interchanging the two binomial factors, using
$\binom m{j+1}\binom{n-1}j=(m/n)\binom n{j+1}\binom{m-1}j$.
The same bound after interchanging $m$ and $n$ therefore gives

$$\frac{|C_n|}{|C_1|}\le
  \frac{a^{n-1}}{M}\max_{1\le l\le\min(m,n)}\binom M l,
  \qquad M=\max(m,n).$$

For $n>p$ the weight in the first Goodman column is

$$D(p,1,n)=\frac{2}{n+1}\binom{n+p}{p+1}\binom{n-2}{p-1}.$$

When $M=n$, for $l\le p+1$ pad each $l$-subset of an $n$-set
with fixed new elements to bound $\binom nl$ by $\binom{n+p}{p+1}$.
For $l>p+1$, the identity
$\binom nl\binom l{p+1}=\binom n{p+1}\binom{n-p-1}{l-p-1}$
and another padding injection bound $\binom nl$ by
$\binom{n+p}{p+1}\binom{n-2}{p-1}$. Indeed $l\le m\le2p$ gives
$0\le l-p-1\le p-1$, and the $n-p-1$-set can be enlarged by
$p-1$ fixed elements. When $M=m>n$, unimodality gives
$\binom ml\le\binom{2p}p\le\binom{n+p}{p+1}$. In either case
$2M/(n+1)\ge1$, which proves the weight bound.

## Exact valence and zeros of the $p$th coefficient

At $a=1$ and $0<b<1$ the Möbius map $(1-z)/(1-bz)$ takes the
unit disk onto the disk of center $1/(1+b)$ and the same radius.
This follows by squaring the inverse condition $|1-v|<|1-bv|$.
Upon dividing its values by the center, the polygon formula at
radius one gives exact valence $\lceil m/2\rceil$. In particular
$m=2p$ gives valence $p$ independently of $b$.

For $2\le n\le m$, write

$$B_n^{(m)}(t)=\frac m n(t-1) P(t),\qquad
P(t)=\sum_{j=0}^{n-1}\binom n{j+1}\binom{m-1}j(t-1)^jt^{n-1-j}.$$

Leibniz's rule gives the Rodrigues formula

$$ (1-t)t^{m-n} P(t)=\frac{(-1)^{n-1}}{(n-1)!}
     \frac{d^{n-1}}{dt^{n-1}}\bigl[t^{m-1}(1-t)^n\bigr].$$

Consequently $P$, of degree $n-1$, is orthogonal to every
polynomial of degree at most $n-2$ for the strictly positive
weight $(1-t)t^{m-n}$ on $(0,1)$. Integrate by parts $n-1$ times.
The boundary terms vanish because the differentiated polynomial
has endpoint zeros of orders at least $n-1$ at both endpoints.
If $P$ had fewer than $n-1$ sign-changing zeros in $(0,1)$,
multiplying it by the product of the corresponding linear factors
would give a nonzero integrand of constant sign, contradicting the
orthogonality. Thus $P$ has precisely $n-1$ simple zeros in $(0,1)$.

Take $n=p$ and $m=2p$. Every interior zero supplies a value
$b=t$ with $C_p=0$. The rational function has a genuine pole at
$1/b$ because its numerator is nonzero there. It cannot be a
polynomial of degree at most $p$, so some later coefficient is
nonzero. At $p=2$, $m=3$ also works, with $b=1/2$ giving
$C_2=0$ and $C_3=1/4$.

## Verification scope

`mobius_opposite_phase.py` checks the polynomial identity and
a finite range of exact Sturm zero counts, verifies an explicit
two-preimage rational fiber, and checks the binomial coefficient
bounds. The all-parameter coefficient and zero-location claims
use the proofs above. There is no new Lean verification.
