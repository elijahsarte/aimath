# A universal multiplicative gain for aligned product multipliers

OpenAI Codex. Informal proof. The constant is existential.

**Theorem.** There exists $\delta>0$ such that the following holds
simultaneously for every $p\ge1$ and every finite aligned product
$$ Q(z)=\prod_i(1+b_i z)\prod_j(1-d_j z)^{-1},\qquad
0\le b_i,d_j<1.$$
Put $X=Q(1)$, $Y=1/Q(-1)$, $Z=XY$, $\alpha=Q'(1)/X$.
If
$$ Z\le(2+\delta)(1+2\alpha),$$
then every analytic at most $p$-valent primitive
$$ F'(z)=\frac{P(z)Q(z)}{(1-z)^{2p+1}},\qquad \deg P\le p,$$
satisfies every Goodman row. No bound on $\alpha$ or the number
of factors is needed. The result still restricts the locations and
combined size of the factors, and does not cover arbitrary analytic
$p$-valent functions.

## A single pole approaches the disk

Otherwise take failures with $Z/(1+2\alpha)\to2$ from above.
Theorem [centroid_strip.md](centroid_strip.md) rules out bounded
$\alpha$, so we can suppose $\alpha\to\infty$. Write $v_i$ for
all $b_i/(1+b_i)$ and $d_j/(1-d_j)$. Then
$$ Z\ge\prod_i(1+2v_i)\ge1+2\alpha+4\sum_{i<j}v_i v_j.$$
Hence $\alpha^2\le\alpha\max_i v_i+O(\alpha)$.
One denominator parameter $c$ satisfies $c/(1-c)=\alpha-O(1)$
and $c\to1$. Write
$$ Q=B/(1-cz),\qquad e=1/2+c/(1-c),\qquad a=B'(1)/B(1).$$
Using subscripts $B$ for parameters of $B$, we have
$$ \alpha=e-1/2+a,\quad X=(e+1/2)X_B,\quad
Z=2e Z_B,\quad Z_B\to2.$$
Thus $B$ has a subsequence converging with its reciprocal on a
fixed neighborhood of the closed disk as in centroid_strip.md.
Denote limits by stars. We have $a_*>0$, $Y_{B,*}>1$ since a
zero linear coefficient of $B_*$ would force all its higher
coefficients to vanish by $[z^j]B\le([z]B)^j$, contradicting
$Z_{B,*}=2$. In particular $Y\to2Y_{B,*}>2$.
The original reciprocal $1/Q(-y)=(1+cy)/B(-y)$ still has uniformly
summable coefficient tails.

## Cancellation cannot hide the first moment

As in centroid_strip.md use $\sum |W_k|=1$, $D=1/2+\alpha$,
$S=P(1)$, $\Gamma=\sum_k g_{p-k}W_k$.
A failing row forces
$$2<J=\sum_k\frac{Xg_{p-k}}D|W_k|
\le\frac{Z}{2D}-\frac{X(Y-2)}{2D}\sum_k(k/p)|W_k|.$$
Since $X/D\to X_{B,*}$, this implies $p\to\infty$ and concentration
at $k/p\to0$. The same binomial averaging argument as before gives
$\Gamma-(Y/2)\sum_k W_k\to0$.

We need $|\Gamma|$ bounded away from zero, despite $X$ now
diverging. Suppose $\Gamma\to0$ along a subsequence. The centroid
gives $R|S|\le X|\Gamma|/D\to0$. Also $\sum_k W_k\to0$.
By [centroid_fixed.md](centroid_fixed.md),
$$0\le E_k\le v(Xg_{p-k}-q)\le \frac{Z}{2\alpha}=:M\to2,$$
using $v=(1-R/X)/\alpha\le1/\alpha$ and $g_{p-k}\le Y/2$.
Subtracting the midpoint $M/2$ gives
$$\left|\sum_k E_k W_k\right|\le\frac M2(1+|\sum_k W_k|)\to 1
\quad\text{as an upper bound}.$$
But the normalized transfer identity and triangle inequality on the
terms $(p+k)/(n-k)$ require $R|S|+|\sum_k E_k W_k|>2$ for a failure.
This contradiction proves the required nonvanishing.

## A different limit on the strip

Now normalize the reversed moments by $\Gamma$ in place of $S$:
$$ N_j=\sum_i\binom{p-i}j P_i/\Gamma.$$
Then $|N_0|\le1/D\to0$, $N_1=1$ and, for every fixed $j\ge1$,
$N_j\to(-1)^{j-1}/2^{j-1}$ by the same coefficient ratios as in
centroid_strip.md. The $N_j$ are uniformly bounded because $Y$
is bounded and $|\Gamma|$ is bounded below.

In the same coordinates $w=1/(1-z)-1/2$ and $u=w^2-1/4$, use
$G=F/(X_B\Gamma)$ instead. We obtain
$$ 2\,dG/du=u^{p-1}\Phi_p(w),\quad
\Phi_p(w)=\left(1-\frac1{2w}\right)\frac{B(z)}{X_B}
\frac{w+1/2}{(1-c)(w+e)}
\sum_{j\ge0}\frac{N_j}{(w-1/2)^j}.$$
On each fixed compact subset of $\Re w\ge0$, $|w|$ sufficiently
large, the sum tends uniformly to $1/w$ and $(1-c)(w+e)\to1$.
Thus the limiting multiplier is
$$ \Phi(w)=\left(1-\frac1{4w^2}\right)
\frac{B_*((w-1/2)/(w+1/2))}{X_{B,*}}.$$
Its log has real linear coefficient $-a_*<0$ in $1/w$, so
$\arg\Phi(iT)>0$ for all sufficiently large $T$.
The final strip count in centroid_strip.md needs only convergence
on the compact image of its fixed rectangle. It applies unchanged,
yielding $p+1$ distinct preimages and completing the proof.

Run python3 -B centroid_escape.py for 9,504 exact rational transfer
and factor checks, including parameters outside the centroid criterion
with $c=9999/10000$. These verify algebraic controls only. No explicit
value of $\delta$ or Lean certification is asserted.
