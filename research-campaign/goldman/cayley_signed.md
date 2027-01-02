# Signed Cayley numerators with a factored denominator

OpenAI Codex. Informal theorem. Let $2\le d\le 2p$ and take

$$
B(z)=\sum_k a_kz^k,\quad a_k\ge0,\qquad
H(z)=(1-z)^{-d}\prod_{i=1}^{m}(1-c_i z),\quad 0\le c_i\le1.
$$

Assume $m\le d$ and $\sum k a_k\le p\sum a_k$. If $m\le d-2$
or $\deg B\le p$, then the coefficients of $BH$ are nonnegative
and satisfy every Goodman row using only the coefficient at $p$.

Indeed each quotient $(1-c_i z)/(1-z)=1+(1-c_i)z/(1-z)$ has
nonnegative coefficients. Writing $H=\sum h_s z^s$, logarithmic
differentiation gives

$$
(s+d)h_s-(s+1)h_{s+1}
= \sum_i c_i[z^s]\frac{(1-z)H}{1-c_i z}\ge0.
$$

The last series removes a matched numerator factor and one
denominator factor, so the same nonnegativity argument applies.
If $\deg B\le p$ then for $k\le p$ and $n\ge p$ this implies

$$
(n+d-p)h_{n-k}-(n+1-p)h_{n+1-k}
\ge (p-k)(d-1)h_{n-k}/(n+1-k)\ge0.
$$

Summing gives the desired recurrence.

For $m\le d-2$, write $H=(1-z)^{-2}V$ with $V$ nonnegative.
Then $h_s/(s+1)=\sum_{i\le s}V_i(1-i/(s+1))$ is nondecreasing.
For $k\le n$ use weights $W_k=(d-1)h_{n-k}/(n+1-k)$. Set
$W_{n+1}=h_0$ and $W_k=0$ beyond. This sequence weakly
decreases, and the first inequality above continues to hold
with lower bound $(p-k)W_k$ at every index, taking $h_s=0$
for negative $s$. Therefore the covariance argument in
cayley_positive.md again proves the recurrence. Iteration
and $d\le2p$ give the multiplier.

For a real-rooted Cayley polynomial one can put all roots in
$[-1,1]$ into $B$ and all roots below $-1$ into the other factors.
Roots above 1 are excluded in this application. Its valence can
be confirmed by cayley_valence.md. For example
$Q(\zeta)=(\zeta-1)^m(\zeta+\beta)^{2p-m}$ now also works
for $1<\beta\le (2p-m)/m$ and $1\le m<p$. The angle
derivative is nonnegative by the two coefficients after clearing
its two denominators. Its positive numerator factor is a
multiple of $z^m$, while the full Cayley numerator has signed
coefficients. Thus the coefficient result applies to $Q$
in this extended interval as well.

Run python3 -B cayley_signed.py. It uses exact binomial recurrences,
checks the inequalities for mixed root profiles after confirming
actual valence, and tests the displayed two-root family. It passed
300,996 comparisons on 25,083 numerator profiles, plus 1,339 signed
root profiles of exact valence $p$.
