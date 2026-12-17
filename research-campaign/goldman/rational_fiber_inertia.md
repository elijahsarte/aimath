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

## The cubic block and a target-dependent joint exclusion for p=2

For `p=2`, write `u=a_1`, `v=a_2`, `x=a_{n-1}`, `w=a_{n-2}`,
`y=a_n`, and `r=|lambda|`. The leading three-by-three block is

    B00 = r^2-|y|^2
    B01 = -lambda*conjugate(u)-conjugate(y)*x
    B02 = -lambda*conjugate(v)-conjugate(y)*w
    B11 = |u|^2+r^2-|x|^2-|y|^2
    B12 = u*conjugate(v)-lambda*conjugate(u)
          -conjugate(x)*w-conjugate(y)*x
    B22 = |u|^2+|v|^2+r^2-|w|^2-|x|^2-|y|^2,

with the lower entries their conjugates. A 2-valent polynomial cannot
have this block negative definite. Thus when `B00<0` and the leading
2-by-2 principal minor is positive, its determinant must be nonnegative.

At `lambda=0`, the Schur complement of `B00=-|y|^2` is

    C = [[|u|^2-|y|^2, u*conjugate(v)-conjugate(y)*x],
         [conjugate(offdiag), |u|^2+|v|^2-|x|^2-|y|^2]].

The coefficient `w=a_{n-2}` cancels. If `|y|>|u|` and `det(C)>0`,
then `B_0` has three negative eigenvalues, contradicting 2-valence.

The full target family can detect exclusions invisible at `lambda=0`.
Fix `c>0` and the real endpoint slice

    a_1=a_2=a_{n-1}=a_n=-c,    a_{n-2}=c*t.

Other middle coefficients are arbitrary. At `lambda=0`, the leading
block is `-c^2 q q^T`, where `q=(1,1,-t)`, so it has only one negative
eigenvalue for every real `t`. For `lambda=c*s`, `0<s<1`, the normalized
block is

    [[s^2-1, s-1, s+t],
     [s-1, s^2-1, s+t],
     [s+t, s+t, s^2-t^2]].

The vector `(1,-1,0)` has eigenvalue `s(s-1)<0`. On its orthogonal
complement, the first diagonal entry is `(s+2)(s-1)<0` and the
2-by-2 determinant is

    s*(s+t)*(s^2+s-4-(s+1)*t).

For every `-4<t<0`, sufficiently small positive rational `s` makes
`s+t<0` and `s^2+s-4-(s+1)t<0`. The 2-by-2 complement is then negative
definite, so the entire block has three negative eigenvalues. Therefore
no 2-valent polynomial can have this endpoint profile.

In fact the same interval is exact for all complex targets on this
slice. Put `lambda=p+iq`, `rho=|lambda|^2`, and `A=p-rho`. If `B_lambda`
is negative definite, its leading 2-by-2 block is negative definite,
which forces `rho<1` and

    D = 2*A-rho*(1-rho) > 0.

The full determinant simplifies to

    det(B_lambda)/c^6 = 4*A*(rho+t*p) + rho*(1-rho)*(t^2-rho).

For `t>=0`, this is positive: if `t^2>=rho`, both terms are
nonnegative; otherwise `4*A>2*rho*(1-rho)` and
`2*(rho+t*p)>=rho-t^2`. For `t<=-4`, put `q=-t`. The determinant is
`rho*(1-rho)*(q^2-rho)-4*A*(q*p-rho)`. Here `p>rho`,
`A<=sqrt(rho)-rho`, and `p<=sqrt(rho)`. The positive term exceeds the
largest possible subtracted term by the ratio
`(1+sqrt(rho))*(q+sqrt(rho))/4 > 1`. Thus no complex target outside
`-4<t<0` makes this block negative definite. The exact slice condition
for a negative-definite target block is therefore `-4<t<0`.

This is a joint exclusion involving `a_n`, `a_{n-1}`, and `a_{n-2}`
that genuinely uses nonzero target values. It characterizes the chosen
block along this coefficient slice, not p=2 valence or the general
endpoint region.

`rational_fiber_cubic.py` checked the explicit entries against both
`LL^*-SS^*` and the full coefficient kernel on 600 exact
Gaussian-rational cases. The slice replay verified 30 negative-definite
witnesses inside the forbidden interval and 456 exact real-target
non-witnesses at sampled values outside it, allowing arbitrary middle
coefficients. These are Python exact checks; the general algebraic
argument is informal and no Lean certification was run. Individual
coefficient consequences remain weaker than classical derivative-root
bounds. This result is only a conditional slice restriction, not a
new full coefficient theorem.

## General p=2 determinant disks for the last low-side coefficient

The cubic block above gives an explicit conditional disk exclusion for
`w=a_{n-2}` with all other endpoint coefficients fixed. Write
`u=a_1`, `v=a_2`, `x=a_{n-1}`, `y=a_n`, and define

    sigma = |lambda|^2
    A = sigma-|y|^2
    d = |u|^2+sigma-|x|^2-|y|^2
    b = -lambda*conjugate(u)-conjugate(y)*x
    c0 = -lambda*conjugate(v)
    e0 = u*conjugate(v)-lambda*conjugate(u)-conjugate(y)*x
    Delta = A*d-|b|^2
    f0 = |u|^2+|v|^2+sigma-|x|^2-|y|^2.

Then `B00=A`, `B01=b`, `B02=c0-conjugate(y)w`,
`B11=d`, `B12=e0-conjugate(x)w`, and `B22=f0-|w|^2`.
The Hermitian determinant formula gives

    det(B) = Delta*B22 - A*|B12|^2 - d*|B02|^2
             + 2*Re(B01*B12*conjugate(B02))
           = K*|w|^2 + 2*Re(L*w) + C,

where

    K = -sigma*A,
    L = A*conjugate(e0)*conjugate(x) + d*conjugate(c0)*conjugate(y)
        - conjugate(b*e0*y) - b*conjugate(x)*conjugate(c0),
    C = Delta*f0-A*|e0|^2-d*|c0|^2+2*Re(b*e0*conjugate(c0)).

The quadratic coefficient simplifies to `K=-sigma*A`. If `A<0` and
`Delta>0`, the leading two-by-two block is negative definite. For
2-valence the full block cannot be negative definite, so its determinant
must be nonnegative. Since then `K>0`, any positive value of

    radius^2 = (|L|^2-K*C)/K^2

excludes the open disk centered at `-conjugate(L)/K` with that radius.
This is a necessary condition for every target `lambda` satisfying the
pivot inequalities. Intersecting the resulting disk complements gives
a two-real-parameter target-region reduction on `a_{n-2}` in terms of
`a_1,a_2,a_{n-1},a_n`; it is not a full characterization.

An exact nonsymmetric Gaussian-rational witness uses

    (a_1,a_2,a_{n-1},a_n)=(-3,-2,-1,3),
    lambda=(-3-i)/4.

Here `A=-67/8`, `Delta=129/64`, `K=335/64`, the forbidden disk has
center `-42/5-(618/335)i` and radius squared `16641/179560`. Choosing
`a_{n-2}` at its center gives determinant `-16641/34304` and three
negative eigenvalues in the full leading block. At `lambda=0` the same
profile has exactly two negative directions, so the nonzero target is
essential. These coefficient coordinates are all distinct from the
previous equal-endpoint slice.

The replay `rational_fiber_cubic_region.py` checked the disk quadratic
against the determinant of the explicit block and the full coefficient
kernel on 600 exact Gaussian-rational profiles. It checked five points
inside/outside the balanced illustrative disk and a separate
nonsymmetric disk center plus two interior/exterior points, all with
full-kernel inertia checks. These are Python exact calculations. The
coefficient criterion and symbolic reductions are informal; no Lean
verification is claimed. The disk condition can be vacuous when its
radius is nonpositive or the pivot conditions fail, and the continuum
of targets still needs reduction before this becomes a finite global
coefficient theorem.

## Four-target exclusion for Gaussian-rational endpoints

A small exact target grid already gives a nontrivial finite union of
excluded disks for nonsymmetric complex endpoint data. Fix

    (u,v,x,y) = (-1, -1/2+i, 1/2-i/2, 1+i/2)

and test the four Gaussian-rational targets below. For each target the
pivot conditions `A<0`, `Delta>0` hold, so 2-valence requires `w` to
lie outside the indicated open disk.

| `lambda` | center in the `w`-plane | radius squared |
| --- | --- | --- |
| `-1/4-i/2` | `8/3-i/3` | `5/144` |
| `-1/4-i/4` | `77/18-37i/18` | `169/648` |
| `1/4-3i/4` | `3/2+i/2` | `1/40` |
| `1/4-i/2` | `164/75+97i/75` | `7921/18000` |

The four disks are pairwise disjoint. Thus the finite-target necessary
condition is the complement of their union in the complex `w` plane.
Each disk center, used as `a_{n-2}`, makes the corresponding full
three-by-three block have three negative eigenvalues. The value `w=0`
lies outside all four disks, so this finite target grid does not rule it
out; it also does not certify that the corresponding polynomial is
2-valent.

`rational_fiber_cubic_region.py` reproduces the disk centers and radii
with exact fractions, checks pairwise disjointness by rational upper
bounds for the radii, and compares each block to the full coefficient
kernel. It passes four center witnesses and the outside point. This is
a finite-target necessary condition for one Gaussian-rational endpoint
tuple. A useful universal reduction of target space or a general closed
form for the intersection remains open.

## A five-point rational ray and a connected forbidden tube

For the same complex endpoint tuple, take the ray

    lambda(t)=t(1-2i),

and sample five exact rational parameters between `1/4` and `3/8`.
The resulting disk complements give a larger finite-target exclusion.

| `t` | disk center | radius squared |
| --- | --- | --- |
| `1/4` | `164/75+97i/75` | `7921/18000` |
| `9/32` | `25408/13125+42152i/39375` | `78252789169/317520000000` |
| `5/16` | `1696/975+868i/975` | `5555449/48672000` |
| `11/32` | `58816/37125+2488i/3375` | `9353404369/282268800000` |
| `3/8` | `256/175+314i/525` | `1681/3528000` |

Each target has `A<0`, `Delta>0`, and positive disk radius, and each
center gives three negative eigenvalues in the full leading block. The
five disks overlap successively. The exact checker uses lower rational
radius bounds from integer square roots and compares their sums with
the squared center distances. Thus their union is a connected open
forbidden tube in the `w` plane; 2-valence requires `w` outside it.

### Continuum certificate on this ray

For the same fixed endpoint tuple, the sampled chain extends to every
real target `lambda(t)=t(1-2i)` with `1/4 <= t <= 3/8`. This is a
continuum statement for this one ray and this one endpoint tuple. It
does not cover arbitrary targets or endpoint data.

Write the determinant of the leading 3-by-3 Schur-Cohn block as
`det B(w)=K|w|^2+2 Re(Lw)+C`, and let
`M=|L|^2-KC`. Direct exact expansion gives

```
A       = -5/4 + 5t^2
Delta   = 5/16 + 7t/2 - 15t^2 + 25t^4
K       = 25t^2/4 - 25t^4
L_re    = -15t/4 + 9t^2/4 + 10t^3
L_im    = 55t/16 - 8t^2 + 5t^3/4
C       = 65/16 - 53t/4 + 115t^2/8 + 35t^3
          - 475t^4/4 + 125t^6
M       = 125t^2/256 + 175t^3/16 + 115t^4/8 - 525t^5
          + 9625t^6/8 + 875t^7 - 3750t^8 + 3125t^10.
```

For a polynomial on `[1/4,3/8]`, its exact Bernstein coefficients in
the affine parameter `s=(t-1/4)/(1/8)` form a convex combination of its
values in the Bernstein basis. The checker computes these coefficients
using rational arithmetic. Every coefficient of `A` is strictly
negative; every coefficient of `Delta`, `K`, `C`, and `M` is strictly
positive. The smallest Bernstein coefficients are respectively
`41/4096`, `75/256`, `251717/262144`, and `75645/1073741824` for
`Delta`, `K`, `C`, and `M`. Thus throughout the closed interval
`A<0`, `Delta>0`, `K>0`, `C>0`, and `M>0`. In particular all forbidden
disks are nonempty and are valid strict negative-definiteness
obstructions for the leading block.

Completing the square gives center `c(t)=-conj(L)/K` and radius
`r(t)=sqrt(M)/K`; the determinant is negative precisely in the open
disk `|w-c(t)|<r(t)`. Since `K=25t^2(1/4-t^2) <= 25/64` and the
Bernstein lower bound on `M` is `75645/1073741824`,
`r(t)^2 > 75645/163840000 > 1/2500`, hence `r(t)>1/50`.
Also `K>=175/1024>1/6`. Coefficientwise absolute-value bounds on the
interval give `|L|<5`, `|L'|<20`, and `|K'|<10`; therefore
`|c'| <= |L'|/K + |L||K'|/K^2 < 1920 < 2000`. Parameters separated by
at most `1/100000` consequently have centers at distance at most
`1/50`, strictly less than the sum of their radii, which is greater
than `1/25`. Partitioning the interval into 12,500 equal steps proves
successive disk overlap and connectedness of the full continuum union.

The origin is outside every disk: `|c|^2-r^2=C/K>0`. This fact is
proved on the whole interval by the strict Bernstein positivity of
`C`, not inferred from the five samples. At the five displayed sample
parameters, the checker additionally verifies the determinant formulas
against `disk_data` and checks each center against the full coefficient
kernel, with inertia three. For every other real `t` in the interval,
the continuum conclusion follows from the exact polynomial identities,
the Bernstein sign certificates, and the leading-principal-minor
criterion. These are exact Python rational checks supporting an
informal mathematical proof; there is no Lean certification. The
underlying Schur-Cohn valence criterion is assumed, and no claim is made
about targets outside this ray or other endpoint tuples.
