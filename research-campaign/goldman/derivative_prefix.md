# A sharp prefix criterion from the derivative recurrence

OpenAI Codex. Informal proof with exact finite arithmetic controls.

Let $p\ge1$ be integral, $1\le q\le p$, and
$F(z)=\sum_{n\ge1} C_n z^n$ analytic in the disk. Suppose that

$$z F''-(q-1+B)F'=P,\qquad B(z)=\sum_{j\ge1} b_j z^j,$$

where $P$ is a polynomial of degree at most $p-2$ (zero when $p=1$).
Suppose every prefix satisfies

$$\sum_{j=1}^m |b_j|\le (2p+1)m+(m\bmod 2).\tag{1}$$

Then **all Goodman rows hold**. No valence premise is needed in this
criterion. In the homogeneous case it suffices that $F'$ have a zero
of order $q-1$ at zero and satisfy (1) for the coefficients of
$zF''/F'-(q-1)$. The inhomogeneous version permits arbitrary initial
coefficients $C_1,\ldots,C_p$ by defining $P$ through its first $p-1$
coefficients and setting the tail by the recurrence below. In particular
critical points away from zero are allowed.

## Derivative envelope

Write $D_t=\binom{2p+t-1}t$, $A_t=(p+t)D_t$ and
$a_j=2p+1-(-1)^j$. Thus $A_0=p$, $A_t$ is increasing and the
right side of (1) is the prefix sum of the $a_j$. The series of $A_t$
is $p(1+z)/(1-z)^{2p+1}$ by differentiation of
$z^p/(1-z)^{2p}$. Taking its logarithmic derivative gives

$$tA_t=\sum_{j=1}^t a_j A_{t-j}.\tag{2}$$

For $1\le k\le p$, put $s=p-k$ and

$$W_k=\frac{k(2p+1)\binom{2p}s}{p(s+1)(2p-s+1)},\qquad
S=\sum_{k=1}^p W_k |C_k|.$$

By [phase transfer](mobius_phase_transfer.md), the Goodman weight at
$(k,p+t)$ is at least $D_t W_k$ for every $t\ge1$. Indeed the
normalized weight is a positive constant times
$((p+t)^2-p^2)/((p+t)^2-k^2)$, increasing from $W_k$.
We show $|C_{p+t}|\le D_t S$.

The required initial-weight inequalities are

$$k/W_k\le p,\qquad
\frac{k}{W_k}\sum_{j=t}^{t+s}a_j\le p a_t.\tag{3}$$

For $s=0$ both are equalities. Otherwise
$\sum_{j=t}^{t+s}a_j/a_t\le s+1+\lceil s/2\rceil/p$, since
the worst starting parity is even. When $s=1$ the value
$pW_k/k=(2p+1)/2$ suffices since $p\ge2$. When $s\ge2$,
$pW_k/k\ge\binom{2p}s/(s+1)\ge p(2p-1)/(s+1)\ge2s+1$,
using $2\le s\le p-1$.

## Comparison by summation by parts

At $n=p+t$ with $t\ge1$ the differential equation gives

$$n(n-q)C_n=\sum_{j=1}^{n-1} b_j(n-j)C_{n-j}.$$

Use induction on $t$. The known tail terms $j<t$ have magnitude
at most $|b_j|A_{t-j} S$ after including the factor $n-j$.
After distributing $S$, the coefficient of $W_k |C_k|$ in the resulting
upper bound for $n(n-q)|C_n|$ is

$$\sum_{j=1}^{t-1}|b_j|A_{t-j}+|b_{t+s}|k/W_k.$$

Replace the isolated last weight $k/W_k$ by a constant block on
$t\le j\le t+s$, keeping the earlier weights. They now form a
nonincreasing nonnegative sequence by (3). Thus (1) allows termwise
replacement of $|b_j|$ by $a_j$ in the sense of the total weighted sum:
multiply each prefix inequality by the drop to the next weight, ending
with zero, and add. The resulting bound is at most $t A_t$ by (3) and
(2). Consequently $n(n-q)|C_n|\le t A_t S$, which proves the claim
since $n-q\ge t$.

## Scope, sharpness and multiple poles

Equality in every prefix and every row holds at $F=z^p/(1-z)^{2p}$,
$q=p$, $P=0$. This function is at most p-valent since
$z/(1-z)^2$ is injective in the open disk (equality at two distinct
points would force their product to be one). The leading slope $2p+1$
cannot be increased in this criterion: for $\epsilon>0$,
$F=(1-z)^{-2p-\epsilon}-1$ has $q=1$ and constant $b_j=2p+1+\epsilon$.
Its coefficients divided by $D_{n-p}$ grow without bound, since the
successive ratios of this quotient are
$(n+2p+\epsilon)(n+1-p)/((n+1)(n+p))=1+\epsilon/n+O(n^{-2})$.
This example has no asserted valence bound.

One explicit family, with arbitrarily many distinct parameters, is

$$F'=z^{q-1}\prod_i(1-a_i z)^{-\alpha_i}(1+\rho_i a_i z)^{\beta_i},$$

with $|a_i|\le1$, $0\le\rho_i\le1$, $0\le\beta_i\le\alpha_i$ and

$$\sum_i(\alpha_i+\tfrac12\beta_i\rho_i(1-\rho_i))\le 2p+1,
\qquad \sum_i\beta_i\rho_i\le1.$$

The powers use logarithms vanishing at the origin. Each factor contributes
$a_i^j(\alpha_i-\beta_i(-\rho_i)^j)$ to $b_j$. The parenthesis is
nonnegative. Bound $|a_i|^j$ by one, then group consecutive odd-even
pairs. Their excess over $2\alpha_i$ is at most
$\beta_i\rho_i(1-\rho_i)$, with an unpaired odd excess at most
$\beta_i\rho_i$. This proves (1). Even with one factor, taking
$a=1$, $\alpha=2p+1-1/8$, $\rho=1/2$, $\beta=1$ exceeds the uniform
per-coefficient limit $2p+1$ at $j=1$. Arbitrary complex powers in
$F'=z^{q-1}\prod_i(1-a_i z)^{-\gamma_i}$ also qualify if
$\sum_i|\gamma_i|\le2p+1$ by the triangle inequality.

The family complements the earlier Möbius-power proof. Some high powers
do not satisfy the prefix condition. The unrestricted Goodman problem
would require other arguments when (1) fails.

## Exact controls

Run `nice -n 15 python3 -B derivative_prefix.py`. It checks 32,800
scalar instances through $p=40$, 8,142 extreme prefix profiles, and
4,400 rational derivative examples including Koebe equality. These are
finite controls. The all-order argument above is informal, without Lean
certification.
