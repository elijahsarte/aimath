# An exact Hermitian fiber criterion for rational valence

OpenAI Codex. Informal proof with Gaussian-rational replay.

Let $f=U/V$ be a nonconstant rational function with coprime
complex polynomials $U,V$ and no pole in the open unit disk.
Set $D=\max(\deg U,\deg V)$. For $\lambda\in\mathbb C$, let
$P_\lambda=U-\lambda V$ and use the fixed degree $D$ for its
reflection $P_\lambda^*(z)=z^D\overline{P_\lambda(1/\bar z)}$.
Define the $D$ by $D$ Hermitian coefficient matrix $H(\lambda)$
of the polynomial kernel

$$K_\lambda(z,w)=
 \frac{P_\lambda(z)\overline{P_\lambda(w)}
       -P_\lambda^*(z)\overline{P_\lambda^*(w)}}{1-z\bar w}.$$

Then $f$ has valence at most $p$ if and only if every
$H(\lambda)$ has at most $p$ strictly negative eigenvalues.
This gives a universal semialgebraic criterion with matrix
entries quadratic in the real and imaginary parts of $\lambda$.

## Factorization and generic root count

For degree $D$, write $P(z)=c\prod_{i=1}^D(z-\alpha_i)$.
The difference of products in the kernel telescopes, giving

$$K(z,w)=|c|^2\sum_{i=1}^D(|\alpha_i|^2-1)
   Q_i(z)\overline{Q_i(w)},\qquad
Q_i(z)=\prod_{j<i}(z-\alpha_j)\prod_{j>i}(1-\bar\alpha_jz).$$

The one-factor difference identity is
$(z-\alpha)(\bar w-\bar\alpha)
-(1-\bar\alpha z)(1-\alpha\bar w)=(|\alpha|^2-1)(1-z\bar w)$.
The kernel is consequently polynomial of bidegree at most
$D-1$ for all generic $\lambda$, and hence at all $\lambda$
by the polynomial identities in the parameter.

If no two root indices satisfy $\alpha_i\bar\alpha_j=1$,
the polynomials $Q_i$ are linearly independent. Evaluate
a vanishing linear combination at $\alpha_1$ to eliminate
its first coefficient, then divide by $z-\alpha_1$ and
iterate. Under this condition the Hermitian matrix is
congruent to the diagonal matrix with entries
$|c|^2(|\alpha_i|^2-1)$, so the number of negative eigenvalues
is the number of interior roots with multiplicity.

## Dense generic fibers

Away from the finite set of critical values and any value
where the leading term drops, the fiber branches are
locally holomorphic and distinct. None is constant since
$f(\alpha_i(\lambda))=\lambda$. An equality
$\alpha_i(\lambda)\overline{\alpha_j(\lambda)}=1$
cannot hold on a nonempty open set: it would make
$\alpha_i$ both holomorphic and antiholomorphic there.
Thus the exceptional set for each branch pair is closed
with empty interior locally, and removing finitely many
pairs leaves a dense set of generic fibers.

If the function is $p$-valent, every generic fiber has at
most $p$ distinct interior roots and its matrix has at
most $p$ negative eigenvalues. A strictly negative
subspace persists under small Hermitian perturbations,
extending the bound to all parameters. Conversely, if a
fiber contains more than $p$ interior points, choose
disjoint neighborhoods of these points inside the disk.
Their images contain a common open neighborhood of the
fiber value, so a nearby generic fiber still contains
more than $p$ interior roots. Its matrix violates the
inertia bound.

## Exact implementation

For coefficients $a_0,\ldots,a_D$, the matrix entry at
indices $i,j<D$ is

$$H_{ij}=\sum_{r=0}^{\min(i,j)}
 (a_{i-r}\bar a_{j-r}-\bar a_{D-i+r}a_{D-j+r}).$$

Its negative inertia can be read from the sign changes in
the real coefficient list of $\det(tI+H)$, omitting zeros.
All the roots are real. After removing zero roots,
Descartes' bounds for positive and negative roots together
are saturated: the sum of the two sign-variation counts
is at most the degree, since consecutive nonzero
coefficients at exponent gap $g$ contribute at most $g$
to the two counts jointly. Hence the variation count is
exactly the number of negative eigenvalues. This yields
a finite system of sign conditions on polynomial coefficients
for searching the two real target parameters.

The replay constructs the matrix from exact Gaussian-rational
coefficients, computes characteristic coefficients by Newton
identities, and checks the known root counts on constructed
polynomials and regular fibers of $z^m/(1-z^{2m})$. It does
not certify a new global p-valence example. No Lean
verification is claimed.

## A polynomial leading-coefficient bound independent of the middle

Let $F(z)=\sum_{j=1}^n a_jz^j$ be a polynomial of degree
$n>p$ and valence at most $p$. Write $J$ for the shift on
$\mathbb C^{p+1}$ with ones on the first lower diagonal,
and set

$$A=\sum_{j=1}^p a_jJ^j,\qquad
  S=\bar a_n I+\sum_{j=1}^p\bar a_{n-j}J^j.$$

At $\lambda=0$ the upper-left $(p+1)$ by $(p+1)$
block of the matrix in the criterion is $AA^*-SS^*$.
Since $a_n\ne0$, $S$ is invertible. The block cannot be
negative definite, so $\|S^{-1}A\|_{\mathrm{op}}\ge1$.
In particular, the operator norm triangle inequality
and $\|J^j\|_{\mathrm{op}}\le1$ give

$$|a_n|\le\|A\|_{\mathrm{op}}+\sum_{j=1}^p |a_{n-j}|
 \le\sum_{j=1}^p|a_j|+\sum_{j=1}^p|a_{n-j}|.$$

Indeed if $|a_n|$ strictly exceeded the first right-hand
side, then $\|S^*v\|\ge(|a_n|-\sum|a_{n-j}|)\|v\|$
would exceed $\|A^*v\|$ for every nonzero $v$, making the
block negative definite. Such a block would give at
least $p+1$ negative eigenvalues of the full matrix.

For the case $a_{n-1}=\cdots=a_{n-p}=0$, the bound is
$|a_n|\le\|A\|_{\mathrm{op}}$ independently of the
coefficients with $p<j<n-p$. The replay gives examples
with arbitrarily chosen large middle coefficients where
violation is witnessed by exact negative inertia.

## Frobenius refinement

The same block argument gives a sharper explicit bound for some
endpoint profiles. Since the powers `J^j` occupy disjoint
subdiagonals,

    ||A||_F^2 = Σ_{j=1}^p (p+1-j)|a_j|^2,

and analogously

    ||N||_F^2 = Σ_{j=1}^p (p+1-j)|a_{n-j}|^2,
    S = conjugate(a_n) I + N.

Both operator norms are bounded by the Frobenius norms and by the
sum of the absolute values of their coefficients, since
`||J^j||_op = 1`. Define

    E(x_1,...,x_p) = min(Σ|x_j|, sqrt(Σ(p+1-j)|x_j|^2)).

Then

    |a_n| <= E(a_1,...,a_p) + E(a_{n-1},...,a_{n-p}).

Indeed, if `|a_n| > ||A||_op + ||N||_op`, the reverse triangle
inequality makes `AA* - SS*` negative definite, contradicting the
p-valence inertia bound. The earlier l1 endpoint estimate follows
by using only the triangle norm bounds. No assumption is made on the
middle coefficients.

`rational_fiber_frobenius.py` exactly checked the block identity and
negative inertia for 12 Gaussian-rational examples with p=2,3,4,5.
Their endpoint entries are all 1/10 and the leading coefficient is
strictly between the new bound and the old l1 bound. The middle
coefficient ranges from zero to magnitude above 1000, confirming its
irrelevance to this block obstruction. This is a Python check of the
finite identities and examples. The matrix norm argument is informal;
no new Lean verification was run.

## A quadratic two-coefficient obstruction for valence one

For `p=1`, the upper-left two-by-two block of `H(lambda)` depends only
on `lambda`, `a_1`, `a_{n-1}`, and `a_n`. Put

    alpha = |a_n|, beta = |a_1|, gamma = |a_{n-1}|, r = |lambda|.

The block is

    [ r^2-alpha^2,          -lambda*conjugate(a_1)-conjugate(a_n)*a_{n-1} ]
    [ conjugate(offdiag),   beta^2+r^2-gamma^2-alpha^2                 ].

Choose the phase of `lambda` to make
`lambda*a_n*conjugate(a_1)*conjugate(a_{n-1})` negative real. Its
determinant then simplifies to

    (alpha^2-r^2)^2 - (alpha*beta-gamma*r)^2.

A univalent polynomial's matrix has at most one negative eigenvalue,
so this principal block cannot be negative definite. If `alpha > beta`,
`lambda=0` makes its upper-left entry negative and determinant
`alpha^2(alpha^2-beta^2)>0`, a contradiction. If `gamma > beta`, take
`r=alpha*beta/gamma < alpha`; the determinant becomes
`(alpha^2-r^2)^2>0` while the upper-left entry remains negative. Hence,
for degree `n>=3`, univalence implies both

    |a_n| <= |a_1|,   |a_{n-1}| <= |a_1|.

This follows from the rational Schur-Cohn criterion stated above;
that criterion and this deduction are informal, not Lean-certified.
The finite replay `rational_fiber_quadratic.py` checked the block
formula, 1,536 strict negative-inertia witnesses across all Gaussian
unit phases and several rational magnitudes, and four equality-boundary
cases. Its middle coefficient tests include zero and large Gaussian
rational values, which do not enter the block.

The same two-by-two negativity does not obstruct valence `p>=2`, where
up to two negative directions are allowed. The general `(p+1)` block
remains `L_lambda L_lambda^* - S S^*`; extracting a similarly simple
joint constraint on two specified coefficients for arbitrary `p` is
still open in this lane.

The separate estimates `|a_n|<=|a_1|` and `|a_{n-1}|<=|a_1|` are
weaker than elementary classical derivative-root coefficient bounds.
For the leading term, the zero product of `F'` gives
`|a_n|<=|a_1|/n`; for the adjacent term, the coefficient of degree
`n-2` in `F'/a_1`, factored over reciprocal derivative roots of modulus
at most one, gives `|a_{n-1}|<=|a_1|`. The joint block threshold has not
been compared with the full classical coefficient region.

## Joint feasible region of the valence-one quadratic block

Keeping all radii in the target parameter gives more than the two
separate coefficient bounds. For `0 <= r < alpha`, the largest
possible determinant over the phase of `lambda` is

    D_max(r) = (alpha^2-r^2)^2 - (alpha*beta-gamma*r)^2.

For this two-by-two block to avoid negative definiteness at every
`lambda`, it is necessary and sufficient that `D_max(r)<=0` for every
`0<=r<alpha`. Starting at `r=0`, where `alpha*beta` must be at least
`alpha^2`, continuity forces the branch

    alpha*beta - gamma*r >= alpha^2-r^2.

Otherwise the determinant becomes positive while the top-left entry is
negative. Maximizing `gamma*r-r^2` over `[0,alpha]` yields the exact
block-feasibility threshold

    beta >= alpha + gamma^2/(4*alpha),  if gamma <= 2*alpha,
    beta >= gamma,                      if gamma >= 2*alpha.

The formulas agree at `gamma=2*alpha`. This is an exact characterization
of when this principal block alone fails to produce a contradiction;
it is only a necessary condition for univalence, not a characterization
of univalence. The replay found exact rational targets below each
branch and checked 5,120 phase/radius cases on the threshold boundary.

The separate consequences `alpha<=beta` and `gamma<=beta` are weaker
than classical coefficient restrictions obtained from the roots of
`F'`. We have not compared the joint threshold with the full classical
coefficient region, and make no novelty claim for it. This quadratic-
family calculation is a structural reduction, not a claimed new
univalent-polynomial coefficient theorem.
For `p>=2`, two negative directions in this block are allowed, so this
specific obstruction does not transfer to the general Goodman cap.
