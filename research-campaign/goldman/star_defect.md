# Large valence with any fixed defect at zero

OpenAI Codex. **Informal theorem proposed for independent audit.**
For each fixed integer $d\ge0$ there exists $p_0(d)$ such that
if $p\ge p_0(d)$ and $F=\sum b_k z^k$ is analytic at most
$p$-valent on the disk, vanishing to order at least $p-d$ at zero,
then **all** Goodman rows hold. No restriction is placed on the
other zeros. This extends star_one.md. The proof does not give a
threshold, does not cover unbounded defects in general, and uses
the same informal analytic inputs. We spell out the uniformity
needed to replace one displaced root by finitely many.

Write $n=2p$, $N_j={n+j-1\choose j}$ for $j\ge0$, zero otherwise.
By factorial cancellation the normalized coefficients and weights are
$$ q_i=n^i b_{p-i},\quad
 \mu_i=\frac{D(p,p-i,p+m)}{N_m n^i}
 =\frac{m}{(m+i)i!}\left(1-\frac{i}p\right)
 \frac{n+m}{n+m-i}\prod_{j=0}^{i-1}(1-j/n),\qquad 0\le i\le d. $$
Set $M=b_{p+m}/N_m$, $Z=\sum(-1)^i\mu_i q_i$,
$R=\sum\mu_i|q_i|$. We exclude sequences $|M|>R$ with
$p\to\infty$. Take strict dilations first to work past the outer
circle. By subsequence and star_all.md we may use exact order
$p-d$ with fixed $d\ge1$. Constants may depend on $d$.

## All displaced zeros have bounded scaled positions

Use the factorization of star_outer.md, rotating so its analytic
logarithm $L_{\rm out}$ has real first derivative $ns$ with
$0\le s\le1+d/p$. Scale the function so that
$$ F=z^p T(1/(nz))\prod_{j=1}^l (1-\bar\alpha_j z)^{-1}
                  \exp L_{\rm out}(z),\qquad
 T(u)=u^{d-l}\prod_{j=1}^l\frac{1-n\alpha_j u}{1+n|\alpha_j|}. $$
Here $l\le d$ lists the additional zeros with multiplicity.
Pass to limits in $s$ and each factor of $T$ separately. Every
limiting factor is nonzero as a polynomial, hence so is $T$ in
the limit. In formulas involving limits use the same letters
for the limits. By the coefficient bounds of star_outer.md the
first finitely many coefficients in $z$ of the analytic product
after $T$, divided by $n^j$ in degree $j$, tend to $s^j/j!$.
Thus
$$ q_i\to Q_i(s)=\sum_{k=i}^d T_k s^{k-i}/(k-i)!. $$
This triangular map is invertible. Hence $R$ stays bounded away
from zero since every weight has a positive lower bound.

If $m\to\infty$, on the saddle circle $v=m/(n+m)$ the coefficient
bound of star_outer.md gives
$$ |M|\le4(1+v)^{2d}(nv)^{l-d}
     \prod_j\frac{1+|\alpha_j|/v}
                    {(1+n|\alpha_j|)(1+v|\alpha_j|)}. $$
Each factor is bounded by $(1+n|\alpha_j|)^{-1}+(nv)^{-1}$.
Since $nv\to\infty$, failure implies $l=d$ and all
$n|\alpha_j|$ bounded.

If $m$ is fixed the limiting left coefficient is
$$ \sum_k T_k s^{m+k}\frac{m!}{(m+k)!}
 =\sum_i(-1)^i\frac{m}{(m+i)i!}Q_i(s)s^{m+i}. \tag{1} $$
For the identity integrate $m u^{m-1}(1-u)^k/k!$ on $[0,1]$.
Failure requires limiting equality, hence $s=1$ and all
$(-1)^iQ_i(1)$ on the same ray. Thus
$T_0=\sum_i(-1)^iQ_i(1)/i!\ne0$. Again there is no missing
factor and every scaled position is bounded.

## Angular normalization and phase slack

Now normalize as in star_one.md, without the previous scale:
$$ F=z^p B H^{-n},\qquad
 B=\prod_{j=1}^d(1-\alpha_j/z)(1-\bar\alpha_j z),\qquad
 t_k=n^k B_{-k},\quad Y=\sum_{k=1}^d|\Im t_k|. $$
The first $d$ modes $t_k$ are bounded, $t_0=1+O(n^{-2})$
is real, and $\theta=\sum_{k>0}|\Im B_k|\le Y/n$.
Use $L,P,E,e,s,\eta$ as in (2) of star_one.md, now rotating
to make $-H'(0)=s\ge0$. These estimates still hold with
constants uniform on the chosen sequence. Indeed, the Blaschke
speed bound becomes $p+O_d(1/p)$, using the scaled position
bound throughout. On radius $1/2$ the Blaschke product modulus
is at least $2^{-p}(1-O_d(1/p))$. The even part $D$ of $B$
is a polynomial in $2-z-z^{-1}$ of degree at most $d$, with
$D-1=O_d(1/p)$ including fixed derivatives on $[0,20]$. Its odd
error and gradient cost $O_d(\theta)$ on the extension to the
disk by Fourier powers. These are exactly the inputs needed for
the matched area proof there. The change in the slope compared
with the Blaschke normalization is $O_d(1/p^2)$, from the
logarithmic derivative of the denominator factors. In the
fixed-row case $s\to1$ still, hence $\eta\to0$.

Set $a_j=n^{-j}[z^j]H^{-n}$. Then
$q_i=\sum_{k\ge i}t_k a_{k-i}$. For fixed $j$,
$$ a_j=s^j/j!+O_j(1/p),\qquad |\Im a_j|=O_j(\sqrt E/p). $$
Indeed the leading term only uses $s$ and all other analytic
coefficients are controlled by (2) of star_one.md. Consequently
$R$ is bounded above and below by positive constants by triangular
inversion.

We have a uniform slack estimate
$$ R-|Z|\ge cY^2-C E/p^2. \tag{2} $$
Rotate the signed sum by $e^{-i\phi}$ to make it nonnegative
real, using zero angle if it vanishes. Boundedness gives
$|\Im(e^{-i\phi} q_i)|\le C\sqrt{R-|Z|}$ by rationalizing
each modulus. The inverse triangular matrix has bounded entries
with imaginary parts $O(\sqrt E/p)$. Hence all rotated $t_k$
have imaginary parts of size at most
$C(\sqrt{R-|Z|}+\sqrt E/p)$. This bounds $|\sin\phi|$ too
since $t_0\ge1/2$ is real, proving (2).

## Coefficients at the comparison point

Use stars to indicate $H=1-z$ with unchanged $B$. We have
$$ \Re M_*=\Re Z_*,\qquad
 \Im(M_*-Z_*)=O(Y/p). \tag{3} $$
Indeed write $M_*$ as the sum over $t_k$ with weights
$N_{m+k}/(n^kN_m)$ plus terms for $\bar t_k$, $k>0$, with
weights $N_{m-k}/(n^kN_m)$. The coefficients of $t_k$ in
$Z_*$ equal the sum of these two weights by the signed
interpolation of tilted_window.md applied to each symmetric
Laurent monomial. For the imaginary difference one needs an
$O(Y/p)$ bound for all $m$ and $O_m(Y/p^2)$ at fixed $m$:
indeed the second weight is $\le n^{-k}$, improved to
$O_m(n^{-2k})$ for fixed $m$.

## Fixed rows

In the limit $Z$ is positive real bounded away from zero, by (1)
applied with $t$ in place of $T$ and $t_0\to1$. This also
implies $Y\to0$ by triangular inversion. For a quantitative
estimate use the same finite coefficient expansion as in
star_one.md. Put $Q_i(s;t)=\sum_{k\ge i}t_k s^{k-i}/(k-i)!$.
Then
$$ Z-M=Z_*-M_*+
 \sum_i(-1)^i\frac{m Q_i(s;t)}{(m+i)i!}(1-s^{m+i})+G. $$
Here $|\Re G|=O_m((\eta+\theta^2+Y\sqrt E)/p)$ and
$|\Im G|=O_m((\sqrt\eta+\theta^2)/p)$. Indeed the subtracted
finite polynomial expansions agree with their limiting formulas
up to polynomials with real coefficients of size $O_m(1/p)$
linear in $t_k,\bar t_k$. Take differences from the value
at $P$ and use (2) of star_one.md. For the real part an
imaginary variation needs a second imaginary factor.

The displayed sum is $mt_0 e+O_m(e^2)$ because
$\sum_i(-1)^iQ_i(1;t)/i!=t_0$. Since
$|\Im Z|=O(Y+\sqrt E/p)$, Taylor expansion of the modulus gives
$$ |M|\le |Z|-m e+o(\eta+Y^2). $$
This contradicts the slack (2) and the slope bound, with exact
equality of the signed comparison if $\eta+Y^2=0$.

## Diverging rows

For all $m\to\infty$, $M_*\to1$ and
$|\Im M_*|=O(Y/(nv))$. This follows by taking ratios of
successive $N_j$ in the explicit coefficient formula above.
The same estimates hold for $Z_*$ by (3), since $nv\to\infty$.
Also
$$ |\Re(Z-Z_*)|\le C(\eta+\theta^2+Y\sqrt E/p),\qquad
 |\Im(Z-Z_*)|\le C(Y\eta+\sqrt E/p+\theta^2), $$
by the triangular formula for $q_i$ and the coefficient estimates
in (2) of star_one.md.

For $v$ bounded below apply the fixed-annulus part of star_one.md
unchanged, replacing its linear $D$ by the even Laurent polynomial
above. All perturbation estimates in that proof are uniform by
the fixed degree and the bounds for $B,D$. The resulting bound is
$$ |M|\le e^{-cp\eta}(\Re M_*+O(p\theta^2)). $$
Since $R$ is bounded below, failure forces $p\eta=O(1)$.
The exponential therefore saves $c'p\eta$. Replacing $\Re M_*$
by $\Re Z$ costs $o(p\eta+Y^2)$. This contradicts (2).

For $v\to0$ use the last section of star_one.md. On the saddle
circle the Laurent product is uniformly bounded and
$|B-D|=O(Y/(nv))=O(Y/m)$ by the scaled coefficient bounds.
The initial Cauchy estimates need only $R$ bounded below, so they
again give $m\eta=O(1)$. The term of degree zero in the expansion
is $M_*$, whose imaginary part is $O(Y/m)$. The estimates for
the remaining integrals therefore transfer verbatim with $Y$
replacing $|y|$, using $m\theta^2=o(Y^2)$. We get
$$ |M|\le |M_*|-c'm\eta+o(m\eta+Y^2). $$
But $|M_*|\le\Re M_*+O(Y^2/m^2)
\le |Z|+o(m\eta+Y^2)$. This again contradicts (2). The exact
case $\eta+Y^2=0$ follows directly by signed interpolation.

This completes the proposed fixed-defect theorem. Run
`nice python3 -B star_defect.py` for exact checks of the signed
interpolation, limiting weights and derivative cancellation.
The analytic argument has no Lean verification.
