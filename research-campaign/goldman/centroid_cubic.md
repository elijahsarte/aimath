# True valence gives a strict improvement over the centroid cutoff

OpenAI Codex. Informal proof with exact arithmetic checks.

For each $p\ge2$, define $c_p$ as the unique root in $(1/2,2/3)$ of
$$g(c)=1+2c-3c^2,\qquad
g(c)=1+\frac{p-1}{2p}\left(2c-1+\frac{p-2}{p+2}c^2\right).$$
For a function analytic and at most $p$-valent in the disk with
$$ F'(z)=\frac{P(z)}{(1-z)^{2p+1}(1-cz)^2},\qquad \deg P\le p,$$
**all Goodman rows hold for $0\le c\le c_p+\epsilon_p$ for some
$\epsilon_p>0$**. The gain is existential and can depend on $p$.
In contrast, for $c_p<c<1$ the centroid condition alone fails to
give the inequalities for every primitive. For example $c_4=3/5$.

## The only possible limiting equality

Use [centroid_fixed.md](centroid_fixed.md) with $Q=(1-cz)^{-2}$.
Its endpoint $g_{p-1}$ is exactly $g(c)$, while
$(1+2\alpha)/X=1+2c-3c^2$. The two tests hold through $c_p$:
$g$ is increasing, $g(1/2)<5/4$, $g(2/3)>1$, and the difference
$g(c)-(1+2c-3c^2)$ is convex and negative at 0 and $1/2$.
At the cutoff, $g(c_p)>1$ so convexity in $s$ implies that
only $s=p-1$, i.e. $k=1$, can reach the leading endpoint.

At $c=c_p$ the column inequalities at each finite $n>p$ are strict.
Indeed for $k=1$, the estimate $L+v(L/2-q)$ uses $L=2$, $q<1$
and $v<\delta$ since $U_1>0$ and $\Delta_1<\Delta_0=\delta$.
For other $k$ we already have $L<2$. The available budget is
$2+s/(n+k)$ as in centroid_sharp.md.

Normalize by $F(0)=0$ and $\sum_k |W_k|=1$ where
$W_k=(-1)^{p-k}\binom{2p}{p-k} k C_k$. A nonconstant primitive
satisfying the centroid condition cannot have all $W_k=0$:
then $P=Bz^p$ and the condition forces $B=0$.
At $c=c_p$, if $X|P(1)|=2$, the column bound
$$ X|P(1)|\le\sum_k\frac{X g_{p-k}}{1/2+\alpha}|W_k|\le2$$
forces $W_k=0$ for $k>1$. By a scalar rotation take $W_1=1$.
The centroid inequality $\Re(g(c_p)/P(1))\ge1/2+\alpha$ then
forces $S=P(1)=g(c_p)/(1/2+\alpha)$ positive real.
This uniquely determines the real polynomial $P$. We next show
that its primitive violates $p$-valence.

## A cubic obstruction from large targets

Keep $1/2\le c\le2/3$ and take the saturated first column above
with $S=g(c)/(1/2+\alpha)$, $D=\binom{2p}{p-1}$.
For $i<p$ its coefficients are
$$P_i=\frac{(-1)^{p-1-i}}D [y^i](1+y)^{2p+1}(1+cy)^2,$$
and the last coefficient fixes $P(1)=S$. Put
$M_j=\sum_i\binom{p-i}j P_i$. For $j\ge1$,
$$M_j=\frac{(-1)^{j-1}}D[y^{p-j}](1+y)^{2p-j}(1+cy)^2,$$
by summing $\sum_{\ell\ge j}\binom{\ell}j(-y)^\ell$.
Thus $M_1=g(c)$, $M_2\le0$, $M_3\ge0$, with negative extraction
indices interpreted as zero.

Use the coordinate $w=1/(1-z)-1/2$, so $\Re w>0$.
Set $t=1/(2w)$, $d=(1+c)/(1-c)\ge3$, and $G(w)=F(z)$.
Then
$$G'(w)=X w^{2p-1}
\frac{(1+t)^{2p+1}P((1-t)/(1+t))}{(1+d t)^2}.$$
The numerator after $X w^{2p-1}$ is
$(1-t^2)^p(1+t)\sum_j M_j(2t/(1-t))^j$.
Using $\alpha=d-1$ and $2M_1=(2d-1)S$, the coefficient of $t$
after division vanishes. The coefficient of $t^3$ is
$$2(d-1)(d^2-3d+1)S-(8d-12)M_2+8M_3>0.$$
Writing $m=2p$, integration therefore gives
$$G(w)/(XS)=w^m/m+A w^{m-2}+B w^{m-3}
+O(|w|^{m-4}+\log |w|),\qquad A\in\mathbb R,\quad B>0.$$
The uniform error in the exterior right half-plane follows from
termwise Laurent integration, allowing a logarithm.

Consider the target $G/(XS)=(iT)^m/m$ for large positive real $T$.
There are $p-1$ inverse roots toward the directions
$\omega^m=i^m$ with positive real part by scaling and Rouché on
small disks around these directions. For $u=\pm iT$ use the centers
$$ w_u=u-A/u-B/u^2.$$
Each has real part $B/T^2$. On the circle of radius $B/(2T^2)$
about $w_u$, expansion gives
$$G(w)/(XS)-(iT)^m/m
=u^{m-1}(w-w_u)+O(T^{m-4}+\log T).$$
The linear term has magnitude $BT^{m-3}/2$ and dominates since
$m\ge4$. Both circles lie inside the right half-plane, so Rouché
adds two distinct roots. This contradicts the valence bound.

## Passing to a neighborhood

Otherwise there would be failures with $c\downarrow c_p$ and
normalized $P$ as above. The centroid estimate uniformly bounds
$P(1)$, and the bounded first $p$ inputs determine $P\bmod z^p$
continuously by truncation. Thus along a subsequence $P$ converges
coefficientwise, and normalized primitives converge locally uniformly
to a nonconstant primitive at $c_p$. The limit remains at most
$p$-valent by Rouché on disjoint small circles around any hypothetical
$p+1$ preimages of a value.

A bounded sequence of failing rows contradicts strict finite
inequalities in the limit. If $n\to\infty$, the normalized transfer
of centroid_analytic.md gives
$$ n C_n/h=R P(1)+\sum_k W_k((p+k)/(n-k)+E_k)
\longrightarrow X P_{\rm lim}(1),$$
with $X$ evaluated at $c_p$. Indeed $R$ converges by a uniform
geometric tail bound for $(j+1)c^j$, and
$0\le E_k\le\delta(Xg_{p-k}-q)$ tends uniformly to zero.
The normalized Goodman budget tends to $2\sum_k|W_k|=2$.
Failure therefore forces the excluded equality
$X|P_{\rm lim}(1)|=2$. This proves the claimed neighborhood gain.

Run python3 -B centroid_cubic.py for 649 exact polynomial expansions,
including the cubic coefficient $3245/448$ in $1/w$ after normalizing
the derivative at $p=4,c=3/5$. The analytic obstruction and compactness
proof are informal. No explicit uniform gain or Lean proof is claimed.
