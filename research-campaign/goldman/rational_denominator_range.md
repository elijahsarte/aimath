# Sharp denominator-degree thresholds for reciprocal-pole transfer

OpenAI Codex. Informal proof with exact integer and rational checks.

Fix integers $d\ge p\ge1$. Every rational series $f=U/V$ analytic
on the unit disk with $f(0)=0$, numerator degree at most $p$, and
denominator degree at most $d$ satisfies the Goodman coefficient
inequalities if and only if

$$d\le2p,\qquad
  \binom d p\le D(p,1,p+1)=\frac{2(2p+1)!}{(p+2)!p!}.$$

This quantifies over the degree-bounded rational class without a
valence condition. When the threshold fails, the resulting
coefficient violations have no asserted valence bound.

## Coefficient transfer for d reciprocal poles

The hook polynomial argument in rational_pole_transfer.md applies
with $d$ reciprocal poles, padded by zeros after cancellation.
For $a=n-p$ and $l=p-k$ the same count over $d$ variables gives

$$M_d(p,k,n)=\binom{n-k-1}{p-k}\binom{d+n-p-1}{n-k}.$$

Thus $|C_n|\le\sum_{k=1}^pM_d(p,k,n)|C_k|$. For each entry
the bound is attained. Set $V=(1-z)^d$ and let $U$ be the
truncation of $z^kV$ to degree $p$. Then $U/V$ has initial
coefficients through order $p$ equal to those of $z^k$.
Its $n$th coefficient is the signed hook count evaluated
at all reciprocal poles equal to one. This establishes that
the degree-bounded coefficient question is equivalent to
the entrywise inequalities $M_d(p,k,n)\le D(p,k,n)$.
At $n=p+1$ the cases $k=1$ and $k=p$ give the two necessary
conditions.

## The first row and its endpoints suffice

For $d\le2p-1$ write $s=2p-d\ge1$. Expanding the factorials gives

$$\frac{D(p,k,n)}{M_d(p,k,n)}
 =\frac{2k(d-p+k-1)!}{(p+k)!}
     \frac{\prod_{j=p-s}^{p}(n+j)}{n+k}.$$

Increasing $n$ by one multiplies the right side by
$(n+p+1)(n+k)/((n+p-s)(n+k+1))$. This factor is at least one
because $(s+1)(n+k)\ge n+p-s$. It therefore suffices to
compare the first row $n=p+1$.

At that row the ratio is a positive constant independent of
$k$ times $k/\prod_{j=d-p}^{p+1}(k+j)$. For real $k>0$,
the derivative of its logarithm has the sign of
$1-\sum_{j=d-p}^{p+1}k/(k+j)$, a nonincreasing function.
The minimum on $[1,p]$ is attained at an endpoint. This
proves sufficiency of the two conditions for $d\le2p-1$.
If $d=2p$ and $p>1$, the $k=1$ test fails. For $p=1$ and
$d=2$, the unique transfer weight equals $D$ at all orders.

## An explicit all-p range

For an integer $1\le s\le p$, put $d=2p-s$. The first-row
criterion holds whenever

$$2^s\ge\frac{(p+1)(p+2)}{2(2p+1)}.$$

In fact $\binom{2p-s}{p}/\binom{2p}{p}$ equals
$\prod_{i=0}^{s-1}(p-i)/(2p-i)$, with each factor at most
one half. This gives a denominator bound within a
logarithmic additive term of $2p$.

The replay checks the factorial formulas, monotonicity,
endpoint minimum and degree threshold exactly over finite
ranges. There is no new Lean verification.
