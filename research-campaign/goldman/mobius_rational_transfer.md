# Complex Möbius powers from rational pole transfer

OpenAI Codex. Informal proof with exact rational replay.

Let $p\ge2$, $p\le m\le2p-1$, and $|A|,|B|\le1$. All Goodman
rows for $F(z)=((1+Az)/(1-Bz))^m-1=\sum_{n\ge1}C_nz^n$
hold if either of the following comparisons holds:

$$\begin{aligned}
D(p,1,p+1)&\ge \frac{m}{p}\sum_{a=p-1}^{m-1}\binom{m-1}{a},\\
D(p,1,p+1)&\ge4\binom m p .
\end{aligned}$$

In particular the second comparison holds when
$2^{2p-m}\ge2(p+1)(p+2)/(2p+1)$. This covers degrees within
a logarithmic additive term of $2p$ for arbitrary phases.
The coordinate family with $m\le p$ is covered by the
half-weight theorem in rational_pole_transfer.md.

## Transfer terms above numerator order p

For $V=(1-Bz)^m$, the numerator $VF$ has coefficient
$u_i=\binom m i(A^i-(-B)^i)$, with
$|u_i|\le |C_1|\binom{m-1}{i-1}$ since $C_1=m(A+B)$.
Write $h_j=\binom{m+j-1}{j}$ for $j\ge0$ and $h_j=0$ otherwise.
Apply the hook transfer to the numerator truncated at order $p$.
The remaining numerator terms each contribute a coefficient of
$V^{-1}$ at the appropriate order. Since its norm is at most $h_j$,

$$|C_n|\le \sum_{k=1}^p M_m(p,k,n)|C_k|+T|C_1|,
\qquad T=\sum_{j=1}^{m-p}\binom{m-1}{p+j-1}h_{n-p-j}.$$

Let $t=n-p\ge1$, $M=M_m(p,1,n)$ and
$R(t)=D(p,1,n)/M$. The formula for the hook count gives

$$M=\frac{t}{p+t-1}\binom{m-1}{p-1}h_t.$$

For $1\le j\le t$, the corresponding tail factor satisfies

$$\frac{p+t-1}{t}\frac{h_{t-j}}{h_t}
 =\frac{p+t-1}{m+t-1}
  \prod_{i=1}^{j-1}\frac{t-i}{m+t-1-i}\le1.$$

The same upper bound holds for $j>t$, whose term is zero.
Thus $1+T/M$ is at most
$\sum_{a=p-1}^{m-1}\binom{m-1}{a}/\binom{m-1}{p-1}$.
Since $R$ is nondecreasing by rational_denominator_range.md,
the first comparison in the statement gives $R(t)\ge1+T/M$.
It also gives the other coefficient comparisons by the
endpoint criterion for the denominator degree.

## A tail bound that grows with the target order

Put $r=(m-p)/p$. For $j\ge1$ the binomial ratio
$\binom{m-1}{p+j-1}/\binom{m-1}{p-1}$ is at most $r^j$.
The product in the tail factor above is bounded by
$x^{j-1}$, with $x=(t-1)/(m+t-2)$, because each ratio in
the product is at most $x$. Summing the geometric series
gives $T/M\le r/(1-rx)\le r (m+t-2)/(m-1)$. Therefore

$$1+T/M\le \frac{m}{p}\frac{m+t-2}{m-1}.$$

In the rational transfer expression for $R(t)/R(1)$ there are
factors $(t+j)/(1+j)$ for $m\le j\le2p$, and an extra factor
$(p+2)/(t+p+1)$. Keep $j=m,m+1$ and bound the other factors
below by one. Since $(t+m+1)/(t+p+1)\ge1$ this gives

$$\frac{R(t)}{R(1)}\ge\frac{p+2}{m+2}\frac{t+m}{m+1}.$$

Consequently $R(1)\ge4$ suffices for $R(t)\ge1+T/M$. Indeed

$$\frac{m(m+1)(m+2)}{p(m-1)(p+2)}
 \le\frac{4p^2-1}{(p-1)(p+2)}\le4.$$

The first inequality uses that $m(m+1)(m+2)/(m-1)$ increases
for $m\ge2$ and $m\le2p-1$. The last inequality holds at every
$p\ge2$. The other coefficient comparisons again follow from
the denominator endpoint criterion. Finally
$\binom m p/\binom{2p}p\le 2^{m-2p}$ by canceling consecutive
factors, giving the explicit power-of-two condition.

The replay checks the numerator reduction on Gaussian-rational
inputs and the tail comparisons in exact arithmetic over finite
ranges. There is no new Lean verification.
