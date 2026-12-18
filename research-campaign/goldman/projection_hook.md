# All Goodman rows from one low-oscillation projection

OpenAI Codex. Informal proof, independent of the polynomial model
and its partial row bounds. Let $F(z)=\sum C_j z^j$ be analytic
on the open unit disk. For some sequence $r\uparrow1$, suppose
on each such circle there is a direction $\alpha$ with
$$ W(\theta)=\frac d{d\theta}\Re(e^{-i\alpha}F(r e^{i\theta})) $$
having at most $2p$ sign changes. The direction may vary with $r$.
Then **every Goodman row at $p$ holds**, simultaneously for $n>p$.
No separate valence assumption or reality condition is needed.

In particular, by the averaging calculation of
[curvature_lift.md](curvature_lift.md), it suffices that
$$ \int_0^{2\pi}
 \left|\Re\left(1+\frac{zF''(z)}{F'(z)}\right)\right|\,d\theta
 <2\pi(p+1),\qquad z=r e^{i\theta}, $$
on regular circles with $r\uparrow1$. This improves the row
coverage there. Sharpness there concerned polynomial models only.

## A positive measure

For one circle write $z=e^{i\theta}$, $d\sigma=d\theta/(2\pi)$,
$w_j=\int z^j W\,d\sigma$. Then $w_0=0$ and
$|w_j|=|w_{-j}|=j|C_j|r^j/2$ for $j>0$. We can exclude constant
$F$, so $W$ is nonzero, real analytic and changes sign an even
number of times. Take $N=2p$ nodes $x_i$ on the unit circle, one
at each sign change, padded by repeated pairs. Put
$$ Q(z)=\prod_{i=1}^N(z-x_i)=\sum_{j=0}^N(-1)^j e_j z^{N-j}. $$
The $e_j$ are elementary symmetric functions of the nodes.
Up to a fixed unimodular multiplier, $z^{-p}Q(z)$ is a product
of real half-angle sines. It changes sign exactly where $W$ does.
Consequently $z^{-p}QW\,d\sigma$ is a positive measure up to one
global phase. Its total variation is
$$ \left|\int z^{-p}QW\,d\sigma\right|
 \le\sum_{k=1}^p 2\binom{N}{p-k}|w_k|. \tag{1} $$

## Division with no constant quotient term

For $t=n-p\ge1$ let $h_m$ be the complete homogeneous symmetric
function in the same $N$ nodes, with $h_0=1$ and $h_m=0$ for
$m<0$. Write
$$ A(z)=\sum_{\ell=1}^t h_{t-\ell}z^\ell,\qquad
 z^{N+t}=Q(z)A(z)+\sum_{j=0}^N (-1)^j L_j z^{N-j}. $$
Using $\sum_i(-1)^i e_i h_{m-i}=0$ for $m>0$ gives
$$ L_j=\sum_{i=0}^j(-1)^i e_{j-i}h_{t+i}. $$
In particular $L_N=0$. Omitting the constant term $h_t$ of the
usual quotient is important for the budget.

These are hook polynomials. To see positivity directly, consider
a weakly increasing row of length $t$ and a strictly increasing
column of length $j$ in the alphabet $1,\ldots,N$. Retain the
pairs in which every column entry is strictly larger than the
first row entry. In the excluded pairs move the first column
entry to the front of the row. This is a weight-preserving
bijection onto the retained pairs of lengths $t+1,j-1$.
The recursion proves that $L_j$ sums precisely the retained
weights, each entry contributing its node. Grouping by first
entry or using the recursion at all nodes one gives
$$ |L_j|\le M_j=\binom{t+j-1}{j}\binom{N+t-1}{t+j}. $$
Indeed $M_0=\binom{N+t-1}t$ and
$M_j(t)+M_{j-1}(t+1)=\binom Nj\binom{N+t-1}t$.
Also $|A|\le H=\binom{N+t-1}{t-1}$ on the unit circle by summing
the complete homogeneous bounds.

## Exact budget

Integrate the division identity against $z^{-p}W\,d\sigma$
and use (1). Pair the terms $j=p-k$ and $p+k$. This gives
$$ |w_n|\le\sum_{k=1}^p
 \left(M_{p-k}+M_{p+k}+2H\binom N{p-k}\right)|w_k|. $$
Since $M_j/(H\binom Nj)=(N-j)/(t+j)$, the coefficient in
parentheses equals
$$ H\binom N{p-k}
 \left(2+\frac{p+k}{n-k}+\frac{p-k}{n+k}\right)
 =\frac{2n(n+p)!}{(p-k)!(p+k)!(n-p-1)!(n^2-k^2)}. $$
Substitution of $|w_k|$ and passage to $r\uparrow1$ give
exactly Goodman's bound.

In particular a strict failure at any row requires every projection
on every sufficiently large circle to have at least $2p+2$ sign
changes of its angular derivative. The proof is a sufficient test.
The valence assumption alone has not been shown to imply this
projection condition.

Run python3 -B projection_hook.py for finite exact checks of the
division identity, coefficient counts and all paired budgets in
the tested ranges. No formal verification.
