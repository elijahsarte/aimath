# Goodman transfer for rotational lifts with residual valence

OpenAI Codex. Informal proof with exact factorial and binomial replay.

For integers $d\ge1$, $0\le r<d$, and $1\le k\le q<n$,
the Goodman weights satisfy

$$D(q,k,n)\le D(dq+r,dk,dn).$$

The existing Lean theorem Goodman.d_positive_scale proves
the case $r=0$. The residual comparison also transfers the
coefficient conjecture from a function $f$ to $f(z^d)$ at
any cap $p=dq+r$ for which the lifted map has valence at most
$p$.

## Binomial comparison with a residual cap

For $1\le k\le q<n$ the factorial formula is

$$D(q,k,n)=\frac{2k(n-q)}{n^2-k^2}
    \binom{n+q}{n-k}\binom{n-k}{q-k}.$$

Under scaling and residual shift, the rational prefactor is
multiplied by $1-r/(d(n-q))\ge1/d$. The case $d=1$ is
immediate. For $d\ge2$, selecting one Vandermonde summand
in each binomial factor gives

$$\begin{aligned}
\binom{d(n+q)+r}{d(n-k)}
&\ge \binom{n+q}{n-k}
      \binom{(d-1)(n+q)+r}{(d-1)(n-k)},\\
\binom{d(n-k)}{d(q-k)+r}
&\ge \binom{n-k}{q-k}
      \binom{(d-1)(n-k)}{(d-1)(q-k)+r}.
\end{aligned}$$

The second residual factor is at least one, since
$r\le d-1\le(d-1)(n-q)$. In the first residual factor
the bottom index is positive and strictly smaller than
the top index, and the top index is at least $d$ because
$n+q\ge3$. Thus that factor is at least $d$ by the
usual binomial row minimum over interior indices.
This compensates for the possible loss of the prefactor.

## Valence and coefficient transfer

For nonconstant analytic $f$, any finite collection of
distinct preimages of one value persists over a small
open neighborhood of that value. Indeed the images of
disjoint neighborhoods of the preimages are open and
their intersection contains that value. Choose a value
in the intersection different from $f(0)$. It has as
many distinct preimages, all nonzero. Each then gives
$d$ distinct roots under $z^d$. Consequently
$f(z^d)$ has valence at most $dq+r$ if and only if
$f$ has valence at most $q$.

The lifted series has coefficients $C_{dk}=c_k$ at
multiples of $d$ and zero elsewhere. At orders $N>dq+r$
that are not multiples of $d$, the coefficient inequality
is immediate. If $N=dn$, then $n>q$ and the displayed
weight inequality transfers the reduced Goodman row.
This applies to the complex Möbius powers and the
exponentials of Möbius maps proved in the accompanying
notes.

The replay checks the two Vandermonde comparisons and
the factorial weight inequality in exact arithmetic.
The residual comparison and the analytic valence bridge
have no new Lean verification.
