# Quarter-dispersion allowance by disjoint pair sampling

OpenAI Codex. Informal strengthening of [projection_error.md](projection_error.md).
With the same notation the following suffices for every Goodman row
on a circle, with the same limsup convention for the full function.
$$ \int |QW|\,d\sigma\le (1+\delta/2)B. $$
In particular one may allow negative mass $\delta B/4$.
Here $N=2p$, the nodes are arbitrary on the unit circle and
$\delta=1-|\sum x_i/N|^2$. The test remains a sufficient condition.

## Elementary symmetric losses

Write $d_l=1-|e_l|/\binom Nl$. Complementation gives $d_l=d_{N-l}$.
For $1\le l\le N-1$, we have $d_l\ge\delta/2$. At $l=1$ use
$1-\sqrt{1-\delta}\ge\delta/2$. If $2\le l\le N-2$, instead
$$ d_l\ge D=\frac{N\delta}{2(N-1)}. $$
Indeed take two disjoint uniform pairs of distinct indices, and
$l-2$ further distinct indices disjoint from both pairs. Choose
one index independently and fairly from each pair. With the further
indices this produces a uniform $l$-subset. Its expected product
conditioned on the pairs and further indices has modulus
$C_1 C_2$, where $C=|x_a+x_b|/2$ on a pair. By AM-GM this is at
most $(C_1^2+C_2^2)/2$, whose expectation is $1-D$.

If $N\ge10$ and $4\le l\le N-4$, use four disjoint pairs instead.
Then $d_l\ge(10/7)D$. Indeed the product of the four $C_i$ is at
most $(C_1^2 C_2^2+C_3^2 C_4^2)/2$. For $X_i=1-C_i^2$,
$\mathbb E X_1 X_2\le (4/7)D$ since conditional on the first
pair the expected loss in the second is at most
$(N-2)/(2(N-3))\le4/7$ by the same second-moment formula.

## First row

In the hook division of [projection_hook.md](projection_hook.md)
with $t=1$ and $0\le j=p-k<p$ we need
$$ \frac{N-j}{j+1}d_{j+1}+\frac j{N-j+1}d_{j-1}\ge\delta, $$
omitting the second term at zero. For $j=0$ use $N\ge2$.
For $j=1$ the first term alone supplies $N\delta/4$.
For $j=2$ the guaranteed multiple of $\delta$ is
$[N(N-2)+6]/[6(N-1)]\ge1$ since $(N-2)(N-6)\ge0$.
For $j=3$ it is
$N((N-3)/4+3/(N-2))/(2(N-1))\ge1$,
equivalent to $(N-8)(N^2-5N+2)\ge0$ after clearing denominators.
For $j\ge4$, $p\ge5$, the two fractions in the display sum to at
least $2p/(p+1)\ge5/3$ by convexity. The first exceeds one and
its dispersion factor improves from $D$ to $(10/7)D$. Thus we
get at least $(5/3+3/7)D>\delta$ when $\delta>0$.
The allowance is sharp for this termwise first-row estimate at
$N=4,j=1,x=(1,1,-1,-1)$, where $d_2=2/3$ and $d_0=0$.

## Other rows

The simplex estimate in projection_error.md actually gives a loss
$N\delta/(N+1)$ for all normalized $h_i$ with $i\ge2$, by
bounding the $i$th power in modulus by the second power under
expectation. The loss on $h_1$ is at least $\delta/2$.
For $t\ge3$ the quotient $A$ on the unit circle therefore has
$|A|\le H(1-\delta/2)$ since the excess from $h_2$ alone over
the half-dispersion target pays for $h_0$:
$$ \binom{N+1}2 (N/(N+1)-1/2)=N(N-1)/4\ge1/2. $$
This absorbs the increased measure allowance.

For $t=2$, $|A|\le N+1-N\delta/2$. Thus
$2(1+\delta/2)|A|\le 2H+\delta$.
In $L_j$ the distinct-letter terms contribute $(j+1)e_{j+2}$.
The first row starts with the least entry and has $j+1$ choices
for its second entry. If $p\ge2$, $j+2<N$ and these terms alone
save at least
$$ \frac{\delta}2(j+1)\binom N{j+2}
 =\delta\binom Nj\frac{(N-j)(N-j-1)}{2(j+2)}
 \ge \delta\binom Nj. $$
Here the last ratio is minimized at $j=p-1$, where it is $p/2$.
At $p=1$ use $L_0=h_2$ and the second-moment bound. This covers
all rows without needing any convergence uniform in $t$.

Run python3 -B projection_pairs.py for exact finite tests. Neither
the analytic argument nor applicability to an arbitrary $p$-valent
function has been certified in Lean.
