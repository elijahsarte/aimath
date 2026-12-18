# Local Goodman inequalities in every row

OpenAI Codex. Informal analytic theorem. Fix integers $p\ge2$ and
$m\ge1$. In a neighborhood of $K^p$ for locally uniform convergence,
every analytic at most $p$-valent $F=\sum b_kz^k$ on the disk with
$F(0)=0$ satisfies
$$ |b_{p+m}|\le\sum_{k=1}^p D(p,k,p+m)|b_k|,\qquad
 K=z/(1-z)^2. $$
The neighborhood may depend on $p,m$. In particular, whenever the
saturated theorem for a fixed row is known with only Koebe powers
as extremizers, the same row holds for arbitrary sufficiently small
clusters of $p$ zeros including zero, by the compactness reduction
of tilted_window.md. The global saturated conjecture is not assumed
in the local theorem.

We give a different second-order argument. The Hessian on the
imaginary perturbations splits into a covariance of counts in a
uniform weak composition and a graph Laplacian in the partial sums.
There is no row cutoff.

## The radial derivative is positive

Use the contradiction setup of tilted_window.md with $m$ in place
of $j$. If the theorem fails, choose a failing sequence converging
to $K^p$, dilating to extend past the circle. By Rouché, the $p$
zeros converge to zero. Normalization as there gives $g\to P=1-z$.
Indeed the output scale tends to one by the coefficient of degree
$p$ and the normalized analytic root on annuli converges to $P$
by the identity for $g^{2p}$ and $g(0)=1$. The rotation setting
$g'(0)$ real negative therefore tends to one. We still have $E\to0$
and now $\sup |g|^2\le4+o(1)$, by taking the Rouché radius
arbitrarily close to one.

Set $d=2p$, $N=m+d-1$ and
$$ a_h={N-h\choose d}/{N\choose d},\qquad
 q_h=a_h-a_{h+1},\qquad
 t_h=\sum_{j\ge0}(-1)^j a_{h+j},\qquad h\ge0, $$
with binomials zero when the top is below $d$. The normalized
linear term in tilted_window.md is $L_1(W)=\sum_{h\ge0}a_h W_{h+1}$.
Its calibrating polynomial with no constant term is
$$ [x^l]\,2\Psi=\frac{(-1)^{l-1}}l
 \sum_{j=l}^m{j+l-2\choose2l-2}a_{j-1},\qquad l\ge1. $$
Indeed this is the same polynomial as there after expanding the
Abel sums, and the linear identity also follows directly from
saturated_window.md. For $x=2-2\cos\phi$, one has
$$ 2\Psi'(x)=
 \sum_{h\ge0}a_h\frac{\cos((h+1/2)\phi)}{\cos(\phi/2)}
 =\sum_{h\ge0}q_h\frac{\sin((h+1)\phi)}{\sin\phi}. $$
The first equality follows by summing the inner polynomials over
$h=j-1$ with variable $y$, giving
$(1-y)/((1-y)^2+xy)$. The second is partial summation. Endpoint
values are by continuity. In particular the Fourier coefficients
at $\pm h$ are $t_h$ by the alternating cosine expansion.

Let $\Delta^2 q_h=q_h-2q_{h+1}+q_{h+2}$. Pascal's rule gives
$\Delta^2 q_h={N-h-3\choose d-3}/{N\choose d}\ge0$, positive at
zero. Expand $q_h=\sum_{r\ge h}(r-h+1)\Delta^2 q_r$.
Each triangular sine sum is nonnegative, since
$$ \sum_{h=0}^r(r-h+1)\frac{\sin((h+1)\phi)}{\sin\phi}
 =\frac{r+2-\sin((r+2)\phi)/\sin\phi}{2-2\cos\phi}\ge0. $$
At $r=0$ this is one. Thus $\Psi'$ is strictly positive throughout
$[0,4]$, and also on $[0,4+\epsilon]$ for some $\epsilon>0$.

## Reduction to imaginary directions

Apply the matching argument and (1) of tilted_window.md on this
enlarged interval. It applies to **any** sufficiently small fixed
polynomial perturbation of $\Psi_B$ vanishing at zero. When
$\kappa>0$ the same failure comparison gives
$h^2=O(\kappa E)$ for the sum $h$ of the absolute imaginary
lower coefficients as defined there, $\theta=o(\sqrt E)$,
and $\Re L_B(W)=O(E)$. When $\kappa=0$, the odd coefficients
and lower coefficients vanish and (1) directly gives the same
bounds under failure. As there $E=0$ is excluded. Perturb the
test in both directions by fixed small multiples of each polynomial
whose first variation is $\Re W_l$. Such polynomials exist by
the triangular Fourier solve in tilted_cluster.md. This gives
$\Re W_l=O_l(E)$ for every fixed mode $l$.

After taking a subsequence, $W/\sqrt E$ converges weakly in the
analytic Dirichlet norm to $iV$, where
$V=\sum_{n\ge1}v_nz^{n+1}$ with $v_n$ real and
$e=\sum(2n+1)v_n^2\le1$. The first mode is absent by the rotation
and the preceding real bounds. Put $U_B=\Re S-(|C|-\Re C)/m$
in the notation of tilted_window.md. Failure requires $U_B<0$.
The constant term of this smooth functional in $W$ is $O(\theta^2)$,
the linear term is $\Re L_B(W)+O(\theta\sqrt E)$, and its quadratic
term on this sequence divided by $E$ tends to the coefficient of
$\tau^2$ in
$$ (1-|[z^m](P+i\tau V)^{-d}|/{N\choose m})/m. $$
Indeed the coefficient functional involves only finitely many
modes and its second derivatives converge. Denote this coefficient
by $J(V)$.

The calibrated integral satisfies $Q_{\Psi_B}(g)\ge-o(E)$ and
$$ Q_{\Psi_B}(g)=\Re L_B(W)+Q_\Psi(g)-DQ_\Psi(P)[W]+o(E). $$
Let $A(V)$ be the negative of the quadratic coefficient of
$Q_\Psi(P+i\tau V)$, first for polynomials then by continuity.
We claim
$$ \liminf U_B/E\ \ge\ A(V)+J(V)+c(1-e) \tag{1} $$
for some $c>0$. Indeed use
$$ Q_\Psi(g)=\int_{\partial\mathbb D}\Psi(|g|^2)
       -2\int_{\mathbb D}\Psi'(|g|^2)|g'|^2 $$
with normalized measures. Keep the term in $|W'|^2$ whole and
expand all other terms through second order as in saturated_kernel.md.
The nonlinear errors are $O(E^{3/2})$ by the same fourth-power
bound, since $\|W^2\|_{\partial}=O(E)$. The remaining quadratic
terms converge after scaling because $W/\sqrt E$ converges strongly
in boundary and disk $L^2$ by the coefficient tail bound, and the
derivatives converge weakly in disk $L^2$. In the negative remainder
the whole term contributes
$2\int \Psi'(|g|^2)|W'|^2/E$. Choose $0<c<\min\Psi'$ on the
enlarged interval. Apply weak lower semicontinuity to the part
with weight $\Psi'(|g|^2)-c$ (the square roots are uniformly
bounded and converge pointwise), and retain the constant part.
The excess of the scaled squared derivative norms over the limit
is $(1-e)/2$ by strong boundary convergence. This proves (1).

## Exact Hessian

Use symmetric matrices summed over ordered pairs $(n,k)$.
For $s=n+k$, $b=|n-k|$, the matrix $H$ of $2(A+J)$ is
$$ H_{nk}=(s+1)(t_b-t_s)+m(a_s-a_n a_k). \tag{2} $$
To check this, for a monomial $x^l$ use the signed sum with
weights $1-2j/l$ of the squared coefficients of $(P+i\tau V)^l$.
In the negative quadratic coefficient the square of
$lP^{l-1}V$ gives
$l(s+1)(-1)^b{2l-2\choose l-1+b}$ by binomial convolution.
The pairing with $P^l$ gives
$$ (l-1)(-1)^s\sum_{j=s+2}^l(l-2j){l\choose j}{l-2\choose j-s-2}
 =l(s+1)(-1)^{s+1}{2l-2\choose l+s}. $$
The sum is zero for $l=1$. For larger $l$ the mean index
in the convolution is $l(l+s)/(2l-2)$. Thus $2A$ has matrix
$(s+1)(t_b+t_{s+1})$ by the Fourier expansion of $2\Psi'$.
On the coefficient side $2J$ has matrix
$$ \frac{d(d+1)}{m{N\choose m}}{d+1+m-s-2\choose m-s-2}
       -m a_n a_k=(m-1-s)a_s-m a_n a_k, $$
where the first binomial vanishes for a negative lower index.
The last term is the square of the imaginary linear variation in
the modulus expansion. Since $t_s+t_{s+1}=a_s$, we obtain (2).

## Covariance of block counts

Choose a uniform weak composition $L_1+\cdots+L_d=m$ of $m$ into
$d$ nonnegative parts. Let
$X_n=\sum_i(L_i-n)_+$ count blocks of $n+1$ consecutive positions
inside a part. Stars and bars gives $\mathbb E X_n=m a_n$.
Indeed the total count over compositions has generating function
$d z^{n+1}/(1-z)^{d+1}$. Further,
$$ B_{nk}=\mathbb E[X_n X_k]/m
   =(m-s-1)a_s+(b+1)a_{\max(n,k)}
           +2\sum_{j=\max(n,k)+1}^s a_j. $$
For an overlapping ordered pair the union is a block. There
are $b+1$ placements when the shorter is contained in the longer
and two for each larger union length up to $s+1$. For disjoint
ordered pairs the generating function is
$d(d+1)z^{s+2}/(1-z)^{d+2}$: distinct parts give $d(d-1)$ choices
and the same part gives $2d$ choices of part and order.
Dividing its coefficient by $m{m+d-1\choose d-1}$ gives the
first term, also when the length does not fit.

Thus $H$ equals the positive semidefinite covariance matrix
$\operatorname{Cov}(X_n,X_k)/m$ plus
$$ R_{nk}=(s+1)(t_b-t_s)+m a_s-B_{nk}. $$
Extend to indices zero. Then $R_{n0}=R_{0k}=0$. For $n\ge k$
the relation $t_i-t_{i+2}=q_i$ gives
$$ R_{nk}=(s+1)\sum_{i=b,b+2,\ldots,s-2}q_i
              -\sum_{i=n}^{s-1}(2i-s+1)q_i. $$

## A Laplacian on partial sums

Set $G_{nk}=R_{nk}-R_{n-1,k}-R_{n,k-1}+R_{n-1,k-1}$
for positive indices. For $n>k$, subtraction gives
$$ G_{nk}=q_{s-1}-q_{n-1}
    -s\sum_{i=b-1,b+1,\ldots,s-3}\Delta^2 q_i\le0. $$
Indeed the first sum in $R$ contributes
$-s\sum\Delta^2q_i+s q_{s-1}-(s-1)q_{s-2}$ and the second
before its minus sign contributes
$(s-1)(q_{s-1}-q_{s-2})+q_{n-1}$.
For adjacent indices $G_{k+1,k}\le-(2k+1)\Delta^2 q_0<0$.
Every row of $G$ sums to zero by telescoping, since $R$ vanishes
for $|n-k|\ge m$. For finitely supported $v$ put
$y_k=\sum_{j\ge k}v_j$. Then
$$ \sum R_{nk}v_nv_k=\sum G_{nk}y_n y_k
 =\sum_{n>k}(-G_{nk})(y_n-y_k)^2
 \ge \Delta^2 q_0\sum_{k\ge1}(2k+1)v_k^2. $$
The coefficient matrices are banded up to finite modifications
with entries $O_m(1+n+k)$, so this conclusion passes to all
finite-energy $V$ by truncation, without defining the infinite
tail sums $y_k$. Combining with (1) shows
$$ \liminf U_B/E\ge (\Delta^2 q_0)e/2+c(1-e)>0. $$
This contradicts failure and completes the local proof.

Run python3 -B tilted_laplacian.py. The auxiliary checks compare
166 weak-composition moments by full enumeration and 2,856 Hessian
entries by rational expansion. The general arguments are informal
and have not been verified in Lean.
