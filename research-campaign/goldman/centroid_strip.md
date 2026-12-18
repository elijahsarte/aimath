# A uniform gain beyond the all-valence centroid threshold

OpenAI Codex. Informal proof. The gain below is existential.

For a finite product
$$ Q(z)=\prod_i(1+b_i z)\prod_j(1-d_j z)^{-1},\qquad
0\le b_i,d_j<1,$$
write $X=Q(1)$, $Y=1/Q(-1)$, $Z=XY$, $\alpha=Q'(1)/X$.

**Theorem.** For every finite $A\ge0$ there is $\epsilon(A)>0$
such that all Goodman rows hold whenever
$$ \alpha\le A,\qquad Z\le 2(1+2\alpha)+\epsilon(A),$$
for every $p\ge1$ and every analytic at most $p$-valent primitive
$$ F'(z)=\frac{P(z)Q(z)}{(1-z)^{2p+1}},\qquad \deg P\le p.$$
There is no bound on the number of factors. For example, both
$Q=1+bz$ and $Q=(1-bz)^{-2}$ work simultaneously at every $p$
through some common interval $0\le b\le(1+\sqrt8)/7+\epsilon'$
with $\epsilon'>0$. Indeed the equality $Z=2(1+2\alpha)$ in
each case is $7b^2-2b-1=0$, and $\alpha$ stays bounded nearby.
No uniform gain as $A\to\infty$ is claimed.

## Packing and compactness

The previous criterion [centroid_sharp.md](centroid_sharp.md)
in fact needs only $Z\le2(1+2\alpha)$. To see this, if $Y>2$
then $X<1+2\alpha$. If $Y\le2$, write $Q=\sum h_j z^j$.
Then $h_0=1$ and $h_1\le1$, since $h_1$ is also the linear
coefficient of $1/Q(-z)$ and that series is nonnegative.
The Toeplitz minors in the earlier proof give $0\le h_j\le1$
for every $j$ by log-concavity and absence of internal zeros.
Thus
$$ X\alpha=\sum_j j h_j\ge\sum_{j\ge1}(X-j)_+
\ge X(X-1)/2.$$
The first inequality bounds tail masses after filling the earliest
positions, and the excess in the second is $\{X\}(1-\{X\})/2$.
Equality requires a polynomial $1+z+\cdots+z^{X-1}$ with integral
$X$, impossible for $X>1$ because $Q$ is zero-free on the closed disk.

Suppose the theorem fails and take a sequence of failures with
$\alpha\le A$ and $Z-2(1+2\alpha)\downarrow0$ from above.
Throughout this proof parameters without sequence indices may vary,
with subscript $*$ denoting subsequential limits. Bounded $Z$
bounds every factor parameter $b_i,d_j$ by some $q<1$ and bounds
their sum by $(\log Z)/2$. Thus the logarithms of the products
normalized to vanish at zero are uniformly bounded on some larger
closed disk of radius $r>1$ by the log series. A subsequence converges
locally uniformly on $|z|<r$ by normality. Hence $Q$ converges to
a zero-free $Q_*$ there, and $X,Y,\alpha$ converge. The packing
argument also holds at the limit by passing the coefficient bounds
to the limit when $Y_*\le2$ (use $h_j\le h_1^j$). Since $Q_*=1$
cannot give $Z_*=2(1+2\alpha_*)$, necessarily
$$X_*<1+2\alpha_*,\qquad Y_*>2.$$

## What failure forces

Normalize as in [centroid_fixed.md](centroid_fixed.md) by
$\sum |W_k|=1$ and put $S=P(1)$, $D=1/2+\alpha$,
$s=p-k$, $L_k=Xg_s/D$,
$\Gamma=\sum g_s W_k$, $J=\sum L_k|W_k|$.
For any failing row $n$,
$$0\le(R/X)(J-X|S|)<(1+v/2)(J-2).$$
Indeed apply the fixed-valence column proof retaining the actual
leading term $R|S|$ instead of its upper bound $RJ/X$, exactly
as in centroid_disks.md. In particular $J>2$, $v\le1$ and $R\ge1$.

The coefficient formula there gives
$$ g_s\le 1+\frac{s}{2p}(Y-2).$$
The constant multiplier is $1-s/(2p)$ and all higher multipliers
are at most $s/(2p)$. Since $Y_*>2$ and $X_*Y_*/(2D_*)=2$,
we obtain
$$ J\to2,\qquad \sum_k(k/p)|W_k|\to0,\qquad p\to\infty.$$
Also $X|S|\to2$ and $\Gamma/S-D\to0$, since its real part is
nonnegative by the centroid and $|\Gamma/S|\le DJ/(X|S|)$.

Define the normalized reversed moments
$$ M_j=\frac1S\sum_i\binom{p-i}j P_i,\qquad M_0=1.$$
For $j\ge1$ the alternating binomial calculation of centroid_cubic.md
gives
$$ M_j=\sum_k\frac{W_k}{S}
\frac{(-1)^{j-1}}{\binom{2p}s}
[y^{s+1-j}]\frac{(1+y)^{2p-j}}{Q(-y)}$$
for $j\le p$, and $M_j=0$ above $p$.
The coefficient multiplier in absolute value is at most $Y$
by binomial comparison. For fixed $j$ it tends to $Y_*/2^j$
whenever $k/p\to0$: each fixed coefficient of $1/Q(-y)$ has
binomial ratio
$\binom{2p-j}{s+1-j-\ell}/\binom{2p}s\to2^{-j}$
by factorial cancellation, and its tail is uniformly summable
by analyticity on the larger disk. This convergence can be averaged
against $W_k$ by the concentration just proved. Explicitly the mass
with $k/p$ exceeding the square root of its weighted mean tends to
zero, and on the remaining indices convergence is uniform by the
sequential criterion. Applying this first to $M_1=\Gamma/S$ gives
$$\sum_k W_k/S\to 2D_*/Y_*,\qquad
M_j\to(-1)^{j-1}D_*/2^{j-1}\quad(j\ge1).$$

## The limiting phase

In the coordinate $w=1/(1-z)-1/2$, $\Re w>0$, set
$u=w^2-1/4$ and $G(w)=F(z)/(X S)$, up to a constant.
Then
$$2\,dG/du=u^{p-1}\Phi_p(w),\qquad
\Phi_p(w)=\left(1-\frac1{2w}\right)\frac{Q(z)}X
\sum_{j\ge0}\frac{M_j}{(w-1/2)^j}.$$
This follows from $P(z)/S=z^p\sum_j M_j(z^{-1}-1)^j$.
The uniform moment bound proves uniform convergence on the closed
right half-plane for sufficiently large $|w|$ to
$$\Phi(w)=\left(1-\frac1{2w}\right)\left(1+\frac{D_*}w\right)
\frac{Q_*((w-1/2)/(w+1/2))}{X_*}.$$

The coefficient of $1/w$ in $\log\Phi$ vanishes and the coefficient
of $1/w^3$ is **strictly positive**. To check this before taking
limits put $a=1/2$, $b_i'=b_i/(1+b_i)$, $d_j'=d_j/(1-d_j)$.
Then $\alpha=\sum b_i'+\sum d_j'$ and three times the cubic
coefficient for the same formula with current $D,Q,X$ is
$$ (a+\alpha)^3-a^3+
\sum_i ((a-b_i')^3-a^3)+\sum_j(a^3-(a+d_j')^3).$$
Indeed the numerator factors transform to
$(1+(a-b_i')/w)/(1+a/w)$, and the reciprocal factors to
$(1+a/w)/(1+(a+d_j')/w)$.
Writing $v_\ell$ for all primed parameters, expansion bounds the
display below by $3\sum_i(b_i')^2+3\sum_{\ell<m}v_\ell v_m$.
If its limit were zero then, since $\alpha_*>0$, a single parameter
would approach $\alpha_*$ and the rest have sum tending to zero
(use $\max v_\ell\ge\sum v_\ell^2/\alpha$).
It must be a denominator parameter. The product ratio would tend to
$1+2\alpha_*$ instead of $2(1+2\alpha_*)$. Here $\alpha_*>0$
also follows directly from the bound on the parameters and the
ratio equality. This proves strict positivity by convergence near
infinity. All coefficients are real, so $\arg\Phi(iT)>0$ for all
large $T$, using the log near 1.

## Counting in a strip

Take a fixed large $R_0$ and write
$$ u=R_0 e^\xi,\qquad
w=\sqrt{R_0}\,e^{\xi/2}(1+e^{-\xi}/(4R_0))^{1/2}.$$
Use $-2\le\Re\xi\le1$, $|\Im\xi|\le\pi$, with the square root
near one. The open strip maps injectively into $\Re w>0$,
and the boundary values at $\xi=\pm i\pi$ have
$w=\pm i\sqrt{R_0-1/4}$. All formulas extend to these closed
edges by the analytic derivatives. Subtract the constant $G(w(-2))$
and define
$$V_p(\xi)=2p\big(G(w(\xi))-G(w(-2))\big)/(R_0 e^\xi)^p.$$
On the smaller closed rectangle $-1\le\Re\xi\le1$,
$|\Im\xi|\le\pi$, this converges uniformly to $\Phi(w(\xi))$.
Indeed integrate the derivative first vertically from $-2$ and
then horizontally. The vertical part is $O(p e^{-p})$. The other
part equals
$$\int_0^{2+\Re\xi}p e^{-p s}\Phi_p(w(\xi-s))\,ds,$$
which converges uniformly by the previous uniform convergence and
uniform continuity of the limit.

Choose $R_0$ large enough that the limiting log is uniformly smaller
than $1/4$ in magnitude, with imaginary part $\gamma>0$ at $i\pi$
and $-\gamma$ at $-i\pi$. For large $p$ we have $|\log V_p|<1/2$
and uniform convergence of logs. For each $\ell=0,\ldots,p$ put
$\xi_\ell=i(-\pi+2\pi\ell/p)$. Solve
$$p(\xi-\xi_\ell)+\log V_p(\xi)=0.$$
For $0<\ell<p$ use Rouché on disks of radius $1/p$ about
$\xi_\ell$. At either endpoint use a disk of radius $\gamma/(2p)$
about $\xi_\ell-\log\Phi(w(\xi_\ell))/p$. These disks are inside
the open strip and disjoint. On each endpoint circle the difference
between the actual log and the limiting endpoint log is less than
$\gamma/2$ by uniform convergence and continuity, so Rouché again
gives one root. Exponentiation gives the same target
$2p(G-G(w(-2)))=(-R_0)^p$ at all $p+1$ distinct points.
This contradicts valence and proves the uniform gain.

Run python3 -B centroid_strip.py for 3,036 exact moment calculations
and cubic controls. These checks support the algebra only. The
compactness, phase and counting arguments are informal. No explicit
value of the uniform gain or Lean verification is asserted.
