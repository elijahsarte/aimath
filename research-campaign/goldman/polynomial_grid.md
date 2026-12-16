# Reduction to rational polynomials with closed-disk valence certificates

OpenAI Codex. Informal analytic reduction with exact certificate
replay. A failure of Goodman for an analytic $p$-valent function
would imply a failure for a polynomial with rational complex
coefficients and a rational certificate of $p$-valence on the
closed unit disk. Polynomial degrees in this reduction are
unrestricted.

## Stability of finite valence on a compact disk

For a holomorphic $f$ on a neighborhood of the closed disk and a
tuple $(z_0,\dots,z_p)$ in the closed disk, use the divided
differences $D_k=f[z_0,\dots,z_k]$ for $1\le k\le p$. At repeated
nodes use the usual continuous extension, obtained by integrating
$f(w)/\prod_{l=0}^k(w-z_l)$ on a surrounding circle and dividing
by $2\pi i$. If all $D_k$ vanish, Newton interpolation with repeated
nodes shows that $f-f(z_0)$ vanishes at the tuple's nodes with at
least their listed multiplicities. The converse follows from the
same interpolation formula. In particular simultaneous vanishing
is unchanged by a permutation of the nodes.

Take $f$ analytic and at most $p$-valent on a disk larger than the
closed disk. Multiplicities also satisfy the valence cap inside the
larger disk since a regular nearby value splits the roots in
disjoint small circles by Rouché's theorem. Thus no closed disk
tuple has all $D_k=0$. The continuous function
$\max_{1\le k\le p}|D_k|$ on the compact tuple space has positive
minimum. On a fixed surrounding circle of radius $R>1$, a uniform
perturbation of size $\epsilon$ changes $D_k$ by at most
$R\epsilon/(R-1)^{k+1}$ by the displayed integration formula.
Consequently sufficiently small uniform perturbations retain
the multiplicity cap on the closed disk.

Suppose the original function on the open disk strictly violates
a row. A dilation $f(rz)$ with $r<1$ close to one retains that
violation by continuity of the finitely many coefficients.
This dilated function is analytic and $p$-valent on the disk of
radius $1/r$. Its Taylor polynomials approximate it uniformly
on a fixed circle between radii one and $1/r$, and the coefficients
can be further perturbed to rational complex numbers, keeping the
constant zero. Cauchy's formula retains the strict coefficient
violation for sufficiently close approximants. The preceding
stability proof gives the closed-disk multiplicity cap.

## A finite rational certificate

For a rational complex polynomial $P=\sum b_tz^t$, the divided
difference as a polynomial in the nodes is

$$
P[z_0,\dots,z_k]=\sum_{t\ge k} b_t h_{t-k}(z_0,\dots,z_k),
$$

where $h_j$ is the complete homogeneous symmetric polynomial
of degree $j$. This follows on distinct nodes by the recursion
for divided differences and hence extends by continuity.
On the unit disk, each monomial changes by at most its
degree times the largest change in one node, by telescoping.
There are $\binom{t}{k}$ monomials in $h_{t-k}$. Therefore the
Lipschitz constant in the maximum node distance is at most

$$
L_k=\sum_{t\ge k} (|\Re b_t|+|\Im b_t|)(t-k)\binom{t}{k}.
$$

Round real and imaginary parts of every node toward zero in
multiples of $1/s$. The rounded nodes stay in the disk and the
distance is at most $2/s$. Thus to certify closed-disk
$p$-valence it suffices that every mesh tuple of length $p+1$
have at least one $D_k$ with a real or imaginary part of
absolute value exceeding $2L_k/s$. The path can stop at any
successful prefix of a tuple. Permutation invariance of the
all-zero condition permits sorted mesh tuples with repetition.
Conversely a closed-disk multiplicity cap ensures this finite
test succeeds for all large enough scales because of the
positive minimum above.

The exact implementation clears all denominators and builds
homogeneous polynomials by the relation
$h_j(z_0,\dots,z_k)=h_j(z_0,\dots,z_{k-1})+z_kh_{j-1}(z_0,\dots,z_k)$.
The replay certifies, among other examples, $P(z)=z-17z^3/50$
at scale 12 after checking 204,738 prefixes. This cubic has exact
valence two by the interior critical points
$\pm\sqrt{50/51}$. These two points also put it outside the
closure of quadratic univalent polynomial lifts, by the argument
in nonlift_dense.md.

## A complete search for strict violations

polynomial_search.py defines finite shells with bounded degree
and rational coefficient height. At a chosen mesh scale, a
strict coefficient violation is certified by rounding each
complex modulus down or up via integer square roots and comparing
the two Goodman sides using rational weights. An increasing
sequence of shells eventually includes each rational polynomial
at arbitrarily fine mesh. The analytic reduction proves that
if Goodman is false, some finite shell will detect this.
The search provides no bound on the necessary shell and no
stopping condition on the side where every row holds.

Run python3 -B polynomial_grid.py for the exact certificate
examples and python3 -B polynomial_search.py for the replay
of 96 independent full-mesh checks with complex coefficients.
The open-disk reduction has no Lean certification.
