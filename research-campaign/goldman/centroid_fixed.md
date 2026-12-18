# Sharp two-column criterion at each fixed valence

OpenAI Codex. Informal strengthening of [centroid_sharp.md](centroid_sharp.md).

Keep the same product $Q$, constants $X,\alpha$, and centroid
condition. **Fix $p\ge1$.** The Goodman inequalities hold for all
rows and every primitive under that condition at this $p$ if and only if
$$X\max\left(1,\frac{[y^{p-1}](1+y)^{2p-1}/Q(-y)}
{\binom{2p}{p-1}}\right)\le1+2\alpha.$$
Here and below coefficient extraction acts on the full series that follows.
A passing $p$ implies every smaller positive integer also passes.
For example $Q=(1-3z/5)^{-2}$ passes exactly at $1\le p\le4$.
As before sufficiency applies to true $p$-valence. A failure of the
test does not disprove any inequality for the genuine $p$-valent class.

## Preserve the exact coefficients

Put $s=p-k$, $q=(2p-s)/(2p)$, $D=\binom{2p}s$ and write
$$ g_s=D^{-1}[y^s](1+y)^{2p-1}/Q(-y),\qquad
 B_m=D^{-1}[y^s](1+y)^{2p}K_m(y).$$
The subscript of $g$ now denotes $s$, not $k$. The ordered tail
inequality of centroid_sharp.md holds with $B_m$ in place of
$K_m(\theta)$, with the same $U_m=K_m(-1)$. Indeed for $i<j$,
$w_i(y)/w_i(-1)$ is $w_j(y)/w_j(-1)$ multiplied by a product
of factors $f_\ell(1)/f_\ell(-y)$ with nonnegative coefficients
and constant term at least one. Thus the needed ordering holds
coefficient by coefficient and persists under multiplication by
$(1+y)^{2p}$ and extraction. The Toeplitz minor step is unchanged.

Consequently $\sum_m B_m=Xg_s-q$ by evaluating the kernel at $z=1$,
and the actual excess satisfies
$$ E_k=\sum_m\Delta_m B_m\le v(Xg_s-q),\qquad
v=\frac{1-R/X}{\alpha}\le\frac{2p}{n+p-1}.$$
If $\alpha=0$ the multiplier is constant and the original centroid
proof applies. Otherwise put $L=Xg_s/(1/2+\alpha)$. The same
column comparison now reads
$$\frac{R g_s}{1/2+\alpha}+E_k
\le L+v(L/2-q)\le 2+\frac{s}{n+k}$$
whenever $L\le2$, since $s=0$ or $k\le p-1$.
Necessity of $L\le2$ follows by the saturated column argument of
centroid_sharp.md taking $n$ to infinity at this fixed $p,k$.
In particular the limiting row captures every obstruction in this
relaxation.

## Why only two columns

Write $1/Q(-y)=\sum_j e_j y^j$, all $e_j\ge0$. The terms of $g_s$
for $j=0,1$ are respectively $1-s/(2p)$ and $e_1s/(2p)$.
For $j\ge2$ the multiplier of $e_j$ is
$$ \frac{s}{2p}\prod_{i=1}^{j-1}
\frac{\max(0,s-i)}{2p-s+i}.$$
This is convex in $s\in[0,p-1]$, being a product of nonnegative
increasing convex functions. Thus the maximum of $g_s$ occurs at
$s=0$ or $s=p-1$. At the latter endpoint
$$g_{p-1}-1=\frac{p-1}{2p}
\left(e_1-1+\sum_{j\ge2}e_j\prod_{i=1}^{j-1}
\frac{\max(0,p-1-i)}{p+1+i}\right).$$
Every product increases weakly with $p$, so the positive part of
the right side is nondecreasing. This proves nesting of the tests.
For the example above the cutoff for $g$ is $28/25$ and
$e_1=6/5$, $e_2=9/25$, all higher $e_j=0$. At $p=4$ equality holds
and $p=5$ fails strictly.

Run python3 -B centroid_fixed.py for 12,240 exact transfers, with
ordered kernel and convexity tests. No Lean certification is claimed.
