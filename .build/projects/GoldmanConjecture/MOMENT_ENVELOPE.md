# Sharp lower envelope for the adjusted ratio gap

The reference is Goodman/Global/TargetMomentRatioGap.lean at 2bc081f.
For fixed p >= 1, n > p and r, absorb the factor j^(2r) into the
nonnegative target weights w_j. Write x_j = j^2 and let M,S,T be
the sums of w_j times 1,x_j,x_j^2 respectively. Adjustment replaces
M,S by U = n^2 M - S and V = n^2 S - T, so

    S U - M V = M T - S^2 = D.

For positive M choose 1 <= k < p with a = k^2 <= S/M <= (k+1)^2 = b.
For p = 1 or M = 0 the determinant vanishes. Otherwise

    (S-aM)(bM-S) <= D <= (S-M)(p^2 M-S).

Indeed, subtracting the left side from D gives exactly

    M sum_j w_j (x_j-a)(x_j-b).

No square lies strictly between a and b. The right inequality follows
by reversing the sign for the outer endpoints 1,p^2. Thus the lower
bound is positive between grid points even without knowing any single
weight. Dividing throughout by M U gives sharp bounds for S/M - V/U
since U >= (n^2-p^2) M > 0 and U is fixed by M,S.

## Attainment and inversion

Equality on either side forces all positive mass onto that chord's
endpoints. For endpoints A < B the unique masses are (BM-S)/(B-A)
and (S-AM)/(B-A). Mixing the lower and upper witnesses preserves M,S
and interpolates D linearly, realizing every intermediate T on at most
four nodes. This characterizes the relaxed nonnegative moment problem.
Additional analytic restrictions on the coefficients may exclude witnesses.

There is also a stability estimate. Let E be D minus its lower bound.
Every off-chord node contributes at least delta times its mass to E/M,
where delta is the smaller available value of (x-a)(x-b) at indices
k-1 and k+2 within [1,p]. The product increases outwards on each side.
Hence off-chord mass is at most E/(M delta) whenever such nodes exist.
This constant is attained by adding mass at a minimizing neighbor to a
positive two-endpoint distribution while keeping the mean in the interval.

## Reproduction

Run `lean GoldmanConjecture/Auxiliary/DiscreteMomentGap.lean` for the abstract
weighted quadratic inequality and adjusted determinant bound, and `python moment_envelope.py` for exact
rational checks. The latter enumerates all ternary coefficient vectors
through p = 7 with weights j^2 times the coefficient divided by seven.
It checks the adjustment identity, endpoint uniqueness, inversion and the stability equality criterion.
The Lean theorem gap accepts a function c bounded by the quadratic on
the support. For stability take c zero at the endpoints and delta elsewhere.
The square-grid specialization and the attainment argument are on paper.

## Three-node inversion and the next adjusted gap

Fix feasible M,S,T and write R = sum w_j x_j^3. For p <= 2 the
weights are already unique. Otherwise choose either endpoint e, with
sign q = +1 for e = 1 and -1 for e = p^2. Tilt by q(x-e). The
remaining grid has tilted mass Ue = q(S-eM) and first moment
Ve = q(T-eS). If Ue vanishes, all original mass lies at e.
Otherwise bracket Ve/Ue by consecutive remaining squares a,b,
using the last interval at the right boundary. Assign tilted masses

    (b Ue - Ve)/(b-a), (Ve - a Ue)/(b-a)

at a,b. Divide each by its tilt and place the remaining original
mass at e. This matches M and hence, by the two tilt equations, S,T.
To see that the remainder is nonnegative, evaluate (x-a)(x-b)
on both distributions. Its sum is fixed by M,S,T and nonnegative
on the original grid. On the reconstruction only e contributes,
with strictly positive multiplier (e-a)(e-b).

Define F(e,a,b) = (e+a+b)T - (ea+eb+ab)S + eabM. The identity

    R - F(e,a,b) = sum w_j (x_j-e)(x_j-a)(x_j-b)

gives a lower bound L = F for the left construction and an upper
bound H = F for the right. Each witness attains its bound. Equality
forces support on the three roots, where the tilt equations and mass
determine the weights uniquely. Mixtures realize every R in [L,H].
Thus even the earlier inversion for M,S,T needs at most three nodes.
Three are necessary in general, e.g. positive weights on all of a
three-node grid, by invertibility of the Vandermonde matrix.

For N = n^2 the adjusted second moment is NT-R. The determinant
after one adjustment therefore ranges over exactly

    [U(NT-H)-V^2, U(NT-L)-V^2].

For a second adjustment by P-x with P > p^2 and M > 0, divide
both endpoints by U(PU-V) to obtain the sharp next ratio gap.
Both denominator factors are positive and fixed throughout.

Lean proves the polynomial identity and both signs for abstract
ordered rings in cubic_identity and cubic_bounds. The fan construction
and ratio corollary are proved here. The Python check additionally
verifies both sparse witnesses, uniqueness at equality, adjusted
moments, and rejection of infeasible second moments.

## Fourth moment and two adjustments

Fix feasible M,S,T,R and put F4 = sum w_j x_j^4. For p <= 4 the
Vandermonde system already determines all weights. For p >= 4 the
following search gives sharp bounds, including on boundary data.

* For the minimum try all pairs of disjoint adjacent pairs of nodes.
* For the maximum try both endpoints and an adjacent pair of interior nodes.

For each candidate and each of its nodes x, call the other three a,b,c.
The required mass at x is

    [R - (a+b+c)T + (ab+ac+bc)S - abcM] / [(x-a)(x-b)(x-c)].

This evaluates the moment functional on a cubic Lagrange basis, so all
four input moments match automatically. Accept the first candidate with
nonnegative masses. To certify it, let Q be the monic quartic with the
four candidate roots. On the grid Q >= 0 for the minimum and Q <= 0 for
the maximum. Since x^4 - Q has degree at most three, the difference
between any feasible F4 and the candidate value is exactly sum w_j Q(x_j).
Equality forces support on the roots, hence uniqueness by interpolation.
Mixtures of the two witnesses fill the interval.

### Why the search always succeeds

For p >= 5 and M > 0 normalize by M. The feasible normalized vectors
are the convex hull of (x,x^2,x^3,x^4) on the grid. Any five vertices
are affinely independent by Vandermonde, so this hull has dimension
four and every facet contains exactly four vertices. Intersect it with
the vertical line fixing the first three coordinates. At the lower end
at least one incident facet blocks downward motion, since all inactive
inequalities have slack and there are finitely many. This works even
for a singleton intersection. Similarly a facet blocks upward motion
at the upper end. Divide the facet equation by its fourth-coordinate
coefficient to obtain a monic quartic on the curve. Its roots are the
four facet nodes, and its sign is respectively nonnegative or nonpositive
on all nodes. In increasing root order the two negative intervals must
be empty of grid nodes for the lower facet. For the upper facet both
exterior intervals and the middle interval must be empty. These are
precisely the two candidate lists. Each endpoint lies in its facet's
simplex, so the recovered masses are nonnegative. Zero mass is trivial.

### Consequence for the ratio gap

With N,P > p^2 multiply weights by (N-x)(P-x). The resulting moments are

    A = NP M - (N+P) S + T
    B = NP S - (N+P) T + R
    C = NP T - (N+P) R + F4.

Thus the determinant AC-B^2 has interval width A times the fourth
moment width. For M > 0 a further adjustment by H-x with H > p^2
gives gap (AC-B^2)/(A(HA-B)), with fixed positive denominator.
Its sharp endpoints follow by inserting the two computed values of F4.

Lean proves the expansion and signs in quartic_identity and
quartic_bounds and the formula for C in twice_adjusted. The facet
existence argument above is on paper. Running python moment_envelope.py
checks both reconstructions, equality cases and double adjustments on
all 3279 test vectors, plus infeasible inputs on either side of the
unique third moment for unit masses at 1 and 4.

## Simultaneous sharp bounds for exterior poles

Fix M,S,T,R and write Z(H) = sum w_j/(H-x_j), with H > p^2.
The same lower and upper witnesses for F4 minimize and maximize Z(H)
simultaneously for every such H. In particular optimizing at one pole
also solves every positive finite mixture of these observables.

For either facet polynomial Q define L(x) = (Q(H)-Q(x))/(H-x).
This is a monic cubic. With e_i the elementary symmetric functions of
the four roots, its coefficients in descending order are 1, E, F, G,
where E = H-e_1, F = HE+e_2 and G = HF-e_3. Then

    Q(H) Z(H) - (R + ET + FS + GM) = sum w_j Q(x_j)/(H-x_j).

Q(H) is positive. The right side has the facet sign and vanishes
exactly for support on the roots. The earlier interpolation argument
therefore gives uniqueness, including when some facet weights vanish.
For fewer than four nodes the input moments already determine all
weights. Lean's resolvent_bound proves the signed inequality given the
pointwise sign and inverse equations. Facet selection and uniqueness
remain paper arguments.

For a tilt N > p^2 the new observable is M + (N-H) Z(H). Its width
is |N-H| times the original width. The two witnesses exchange roles
when N < H, and every feasible measure attains the common value at
N = H. For M > 0 normalization divides both endpoints by NM-S.
The Python sweep evaluates the tilted sums directly at a half-integral
pole and checks all three regimes against resolvent_envelope.

### The same pair controls all higher powers

Set t = 1/H. Divide the displayed residual identity by Q(H) and
subtract the equality for the corresponding facet witness w*. Comparing
coefficients of t^(k+1) for k >= 4 gives

    F_k(w) - F_k(w*) = sum w_j Q(x_j) h_(k-4)(x_j,a,b,c,d),

where h_n is the sum of all monomials of degree n in its five formal
arguments, each counted once before evaluation. Indeed the generating
factor for each node is t^5 divided by the product of (1-yt) over
those five arguments, including multiplicities. All arguments are
positive, so each coefficient has the required sign term by term.
This coefficient argument matters because pointwise ordering of two
generating functions alone would not imply coefficientwise ordering.

## Arbitrary order and propagation of endpoint error

Prescribe F_0 through F_(d-1), with 1 <= d <= p. The same two
distributions extremize every F_k for k >= d on the positive grid.
To construct them, enumerate d-element root sets A. At each unselected
node x the sign of Q(x) = product over a in A of (x-a) is determined
by the parity of the number of roots above x. Keep constant signs,
positive for the minimum and negative for the maximum. At each root a
apply the given moments to Q(x)/(x-a) and divide by Q'(a). These are
the unique interpolating weights. Reject negative weights.

For p > d and positive mass, the normalized hull of (x,...,x^d) has
dimension d by Vandermonde. Each facet contains exactly d nodes since
a hyperplane cuts the curve in at most d points. As in the quartic
argument, facets blocking the two vertical directions provide both
signs and nonnegative weights. For d = p use the full grid for both.
Zero mass requires all moments zero and admits both endpoint choices
with zero weights (use the first or last facet of the hull for p > d).

Lean's all_powers proves comparison given the sign and matching
hypotheses. Use f = 1 and order the two lists with the proposed larger
one first, omitting zero weights. More generally let D(f,n) denote
the difference of the two integrals of f(x)x^n. The recursion

    D(f,n+1) = D(f(x)(x-a),n) + a D(f,n)

transfers d matching conditions to d-1 after multiplying by x-a.
After all roots, the sign hypotheses give nonnegativity at every
degree. Removing the roots in reverse order preserves this conclusion
by induction from D(f,0) = 0 at each step. This works over ordered
rings without division. Existence and uniqueness remain on paper.

For either endpoint v let E_k = |F_k(w)-F_k(v)|. Iterating the same
recursion with zero initial differences gives

    E_(d+r) = sum_j w_j |Q(x_j)| h_r(x_j,A).

Indeed each removal convolves with 1,a,a^2,... and shifts by one.
Hence equality at any k >= d forces support on A and thus w = v.
If E_d > 0 and u,U are the smallest and largest grid nodes outside A,

    h_r(u,A) <= E_(d+r)/E_d <= h_r(U,A).

This follows by weighted averaging and monotonicity. Both constants
are sharp even at fixed data when all d witness weights are positive.
Add small mass at the chosen outside node and subtract that mass times
its Lagrange interpolation weights on A. This preserves the prescribed
moments and leaves the original root masses nonnegative.

The exact power_witnesses search considers up to binomial(p,d) sets.
Running python moment_envelope.py also sweeps all binary vectors
weighted by j/3 for p through seven and every d <= p. It compares
orders three and four with the specialized solvers and checks the
error formula and equality criterion through degree d+6.

## Joint power errors and their exact radial extent

The separate error bounds above leave open which ratios can occur
together and how large the first error can be at those ratios.
Fix a signed facet witness v on d roots A with d < p. Write σ for
the sign of Q off A, m = p-d, and E_k = σ(F_k(w)-F_k(v)).
For w distinct from v, t = E_d is positive. Consider the profile

    e = (1, E_(d+1)/t, ..., E_(p-1)/t).

For each a in A replace the entire row simultaneously by

    (e_0, e_1-a e_0, ..., e_(m-1)-a e_(m-2)),

leaving a one-entry row unchanged. The result consists of moments
of orders 0 through m-1 of a probability law on the m outside nodes,

    λ_x = |Q(x)| w_x / t.

Indeed the full sequence starts with d zeros. Each shift maps
u_k to u_(k+1)-a u_k, multiplying the signed measure by x-a and
removing one leading zero. After d shifts the witness disappears.
The first stored entry remains one. Lean proves this transformation
and nonnegativity in `stripErrors_tower` and `stripErrors_positive`.

Conversely invert the outside Vandermonde system and reject any
negative λ. Set h_x = λ_x/|Q(x)| off A. Solve the d root equations

    sum over a in A of h_a a^k = -sum outside A of h_x x^k,  0 ≤ k < d.

Then σ times the moment sequence of h has the required initial zeros
and the same filtered row. Lean's `stripErrors_injective` gives the
original profile back. Both inversions are unique. All candidates
therefore have the form w = v+t h, with exact closed scale interval

    0 ≤ t ≤ min over h_a < 0 of v_a / (-h_a).

There is a negative root entry since the outside mass of h is positive
and the total is zero. Lean's `error_ray_limit` certifies the interval
given a tight decreasing coordinate. At zero scale the profile itself
is undefined. A zero upper limit rules out that direction entirely.

Thus for strictly positive root weights the profiles form an
(m-1)-simplex, the invertible linear image of the probability simplex.
Its vertices are the single-outside-node profiles from the homogeneous
series above. For zero root weights intersect it with h_a ≥ 0 at
each such root. At prescribed positive scale t the exact additional
cuts are h_a ≥ -v_a/t at every root. All subsequent normalized errors
are determined by the same h. The inversion and simplex argument
here are on paper.

For example on 1,4,9,16 take v = (1,1,0,0) and profile (1,14).
The filtered mean is 14-1-4 = 9, forcing all outside probability
onto 9. This gives h = (1/24,-1/15,1/40,0) and maximum scale 15.
Changing v to (1,0,0,0) blocks the same direction.

Run `python -B error_rays.py` for both orientations through p = 7.
The sweep compares the two smaller inversions with direct full-grid
inversion, reconstructs the source, checks a binding coordinate and
tests a step beyond the limit. It also checks blocked vertices at
zero mass and rejects malformed and infeasible profiles.

### Sharp common scale given one more error

Suppose at least two nodes lie outside A. Fix only the ratio
r = E_(d+1)/E_d. What largest t works simultaneously for every
normalized simplex profile with that ratio? Include blocked directions
in this question, so the answer can be zero. The filtered law has mean
mu = r - sum(A), which must lie between the extreme outside nodes.

Write Q for the monic root polynomial and sigma for its common sign
outside A. Applying the vanishing lower moments of h to the cardinal
polynomial Q(X)/((X-a)Q'(a)) gives the exact depletion at root a,

    -h_a = sum_x lambda_x c_a(x),
    c_a(x) = sigma / ((x-a) Q'(a)).

For each root take the upper hull of the points (x,c_a(x)). A hull
edge spanning mu gives an affine majorant b_a + s_a x. Its value
M_a at mu bounds expected depletion and is attained by mixing the
edge endpoints to mean mu. This also works at either domain endpoint.
The sharp common scale is therefore

    L = min over M_a > 0 of v_a / M_a.

Some M_a is positive because every law adds positive outside mass.
The contact law for any minimizing root violates that root constraint
at every t > L. The maximizing laws for different roots need never
be realized together. Lean proves the expectation bound and both
directions of this certificate in depletion_line and uniform_error_scale.
The cardinal polynomial derivation and hull construction remain on paper.

For roots 1,4 and v = (1,1,0,0,0), take r = 21. Concentrating at
16 gives scale 36. Mixing 9 and 25 with probabilities 9/16 and 7/16
has the same mean 16 but exhausts root 4 at just 45/2, the sharp
guarantee. Thus testing only adjacent outside nodes can overestimate L.

The sorted hull scan removes the middle of each triple with
nondecreasing slopes. Each point is pushed and popped at most once.
Including root products, conditional_scale.py uses O(dp) arithmetic
operations and O(p) auxiliary space. Run python -B conditional_scale.py
to check every knot and intervening midpoint for selected facets through
p = 8 against all bracketing pairs via the full inverse moment solver.

### Sharp common scale for an interval of the next error

Now fix a closed interval r_low <= r <= r_high for the ratio
E_(d+1)/E_d. The filtered mean mu = r - sum(A) runs over the
intersection of [r_low - sum(A), r_high - sum(A)] with the outside
node range. Each root load M_a(mu) is the least concave majorant of
its finite load points, hence piecewise linear concave. Its maximum
U_a over the interval is attained at an interval endpoint or a hull
vertex inside it. The sharp common scale for all profiles with ratio
in the interval is

    L = min over U_a > 0 of v_a / U_a.

Indeed every admissible profile has some mu in the interval, so a
scale t must satisfy t M_a(mu) <= v_a for every root and every mu.
Thus t <= L. Conversely attain U at a contact law for the minimizing
root and its maximizing mean mu*. This mean lies in the interval,
and the exact-mean certificate at mu* proves that t > L violates that
root. The maximum may occur at an interior hull vertex rather than
an endpoint, so checking the two endpoint ratios alone can lose the
sharp bound.

On each hull segment the bound is a convex combination of its two
endpoint loads. Lean's interval_segment_bound proves that an affine
majorant covering the support transfers to any unit-mass law with
mean in the segment. interval_contact_limit proves that an attaining
contact law limits every common scale. Python's maximum_support and
range_scale scan the hull vertices once per root and return the
maximizing mean, line and law.

For roots 9,16 at p = 6 with v at indices 3,4, the outside nodes are
1,4,25,36. The root-9 load hull contains (1,1/56), (4,1/35) and
(36,-1/189), so its maximum is the interior node 4. Root 16 peaks at
25 with load 1/63. On the full ratio interval [26,61], whose mean
interval is [1,36], the sharp common scale is 35. The exact endpoint
scales are 56 and 140, so neither endpoint detects the interior
contact. The regression checks this example and 272 interval cases.

### Fixing a longer prefix and an interval for the next error

Now fix filtered moments m_0 through m_(K-1) of the outside law and
let moment m_K range over a closed interval [lo,hi]. The feasible
laws form a compact polytope. A linear depletion functional attains
its maximum at an extreme point. At an extreme point at most K+1
nodes are positive: K when the next-moment bound is inactive, and
K+1 when it is active. On K+1 nodes the weights are affine in m_K.
Intersecting the nonnegativity half-lines with [lo,hi] gives a
segment, so its endpoints contain every such extreme point.
Enumerating the K-node and K+1-node supports therefore gives the
exact maximum U_a for every root a, and min over roots v_a/U_a is
the sharp common scale.

A dual certificate uses a degree-at-most-K polynomial

    q(x) = sum_(j<K) c_j x^j + c_K x^K

that majorizes the root cost on the grid. Matching the fixed
moments gives E[c_a] <= sum_(j<K) c_j m_j + c_K m_K. If c_K >= 0
bound m_K by hi; if c_K <= 0 bound m_K by lo. Lean's
intervalPoly_bound proves this bound, and intervalPoly_scale uses
majorants for all roots plus an attaining contact law to prove the
exact common-scale criterion t <= L. This generalizes the mean
interval theorem and its linear majorant.

`interval_conditional` shifts a raw error prefix through all facet
roots, then enumerates the extreme supports. For K equal to the
number of outside nodes, the fixed moments determine the law
uniquely and the interval is only checked for consistency. For
K = 1 the function agrees with range_scale on the full ratio
interval, including the interior peak 4 for roots 9,16. The
regression checks every signed facet through p = 7 with a three-term
raw profile. It verifies 40 root envelopes and 11 strict interior
maximizing next moments, checks equality with prefix_scale.conditional
at each returned peak, checks sampled exact prefixes against the
interval bound, and rejects reversed, empty and malformed slices.
Run `python -B prefix_scale.py`.

### A two-dimensional box for the next two errors

Fix k filtered moments and let the next two raw normalized errors vary
independently in a rectangle [l0,h0] x [l1,h1]. The feasible laws form
a compact polytope in moment space. An extreme point has at most k+2
positive nodes: k when both box constraints are inactive, k+1 with one
active bound, and k+2 with both active. The solver enumerates these
three support sizes. For k+2 nodes the weights are affine in the two
raw coordinates, so the feasible set is a rational polygon cut from the
rectangle by nonnegativity half-planes. Exact polygon clipping lists
its vertices, which contain the maximum of every linear root load.

A dual certificate uses a degree-at-most-k+1 polynomial

    q(x) = sum_(j<k) c_j x^j + c_k x^k + c_(k+1) x^(k+1)

that majorizes the root cost on the grid. Matching the fixed moments
leaves the last two moment terms. Each coefficient selects the larger
or smaller corner of its coordinate interval independently. Lean's
`intervalLead2` records that endpoint sum, `intervalPoly_bound2` proves
the majorant bound, and `intervalPoly_scale2` proves the exact common
scale criterion from all root majorants plus one attaining contact law.

`box_conditional` shifts a raw error prefix, searches the three support
sizes, clips the affine polygons, and returns the sharp scale, limiting
root, maximizing raw pair, contact law and per-root envelopes. If the
first new raw error is fixed to one value, the function agrees exactly
with `interval_conditional` on the second one. The regression checks
60 root envelopes, 7 strict interior maximizing pairs and 32 such
slices across signed facets through p = 7. It checks sampled exact prefixes and contact moments, and rejects reversed and empty boxes.

### A three-dimensional box for the next three errors

The same construction extends to three independently varying raw errors.
After fixing k filtered moments, introduce the three raw parameters
t0, t1, t2.  Their filtered moments are affine functions with a
unit lower-triangular coefficient matrix.  An extreme feasible law
has at most k+3 support nodes.

* With k nodes the three parameters are determined by the law.
* With k+1 nodes the weights are affine in t0; clipping the weights and
  the box bounds for t1 and t2 leaves an interval, whose endpoints are
  candidates.
* With k+2 nodes the weights are affine in (t0,t1); the third filtered
  moment is affine as well.  Polygon clipping cuts the box by the
  nonnegativity and t2 bound half-planes.
* With k+3 nodes all weights are affine in (t0,t1,t2).  The feasible
  polytope is the cube cut by nonnegativity half-planes.  Enumerating
  all intersections of three boundary planes, and retaining feasible
  points, gives its exact vertices.

Every root load is linear in the law, hence attains its maximum at
one of these exact vertices.  `cube_conditional` returns the sharp
scale, limiting root, maximizing raw triple, contact law and every
per-root envelope.  The dual view uses a degree-at-most-k+2 majorant;
Lean's `intervalLead3` and `intervalPoly_bound3` prove the resulting
three-endpoint majorant bound.  `verify_cubes` checks 20 root
envelopes and 12 lower-dimensional slices against `box_conditional`
and point evaluations, and rejects an empty box.

### General three-moment polytopes

The next natural uncertainty model couples the three raw errors.
Let the triple (t0,t1,t2) lie in any nonempty bounded rational
polytope described by affine inequalities

    a + b*t0 + c*t1 + d*t2 >= 0.

After fixing k filtered moments, introduce the first size-k raw
coordinates u on a support of size k+d, where 0 <= d <= 3.  The
lower-triangular map from raw to filtered moments makes every support
weight and every raw moment an affine function of u.  Nonnegativity
of the size weights and the given polytope inequalities therefore cut
a bounded polytope in dimension d.  Its vertices are found by solving
every d-by-d boundary system and retaining the feasible solutions.

Every extreme feasible law has at most k+3 support nodes.  A full
support has d=3 and is covered directly; supports of sizes k, k+1
and k+2 are the d=0,1,2 boundary faces.  Since every root load is
linear in the law it attains its maximum at one of these vertices, so
`polytope3_conditional` returns the exact sharp common scale and
contact laws for every root.  The cube solver is the special case of
the six coordinate inequalities.

For the dual view, any bounding box of the polytope has independent
three-moment endpoints.  Lean's `intervalPoly_bound3` certifies the
corresponding degree-at-most-k+2 majorant for the box, which remains
valid on the smaller polytope.  The polytope vertex enumeration and
sharpness certificates are checked in exact rational arithmetic.
`verify_polytopes` compares the solver with `cube_conditional` on 21
envelopes, checks 12 exact t2 equality slices, and verifies 12 coupled
simplex budgets against point evaluations and their bounding cubes.
One extra case fixes a two-error prefix so support reaches all five
outside nodes, exercising the saturated k+r face.
The coupling is strict in 3 cases: for p=5 with one root at index 5,
the simplex scale exceeds the bounding-cube scale by a factor of about
1.027704.  Thus the coupling cannot be discarded by checking only the
bounding box.  The test also rejects empty and malformed polytopes.
Run `python -B prefix_scale.py`.

### Arbitrary finite raw error tails

The construction extends to any dimension r.  Fix k normalized errors,
let the next r raw errors lie in a bounded rational polytope P in Q^r,
and write its affine constraints in raw coordinates.  For a support
of size k+d, 0 <= d <= r, the first d filtered moments are determined
by the first d raw coordinates because the raw-to-filtered moment may
is unit lower triangular.  The support weights and all r raw moments
are affine in those d coordinates.  Nonnegativity of the weights and
the inequalities of P therefore define a bounded d-dimensional
polytope.  Exact vertex enumeration gives every extreme feasible
law on that support, and every extreme law has at most k+r support
nodes.  `polytope_conditional` infers r from the constraint length and
returns the sharp scale and complete contact envelopes.

For the dual certificate, `intervalTailMoment` contracts a polynomial
tail with consecutive monomial moments.  `intervalLeadList` sums the
sign-selected endpoints of a list of independent moment intervals,
and `intervalPoly_boundList` proves in Lean that a degree-at-most-k+r
majorant bounds every law satisfying those r interval constraints.
Any bounded polytope has a bounding box, so the same Lean bound applies
to its feasible laws; exact rational vertex enumeration supplies the
attaining contact law and sharpness.

The regression tests two four-moment cases with one and two roots.
It checks 3 general envelopes, 4 exact cube slices (including the case
where fixing the first raw error extends the fixed prefix), and 2
four-moment simplex budgets, plus malformed inputs.  The cost is
exponential in r through vertex enumeration, but each fixed-dimension
problem uses only exact rational arithmetic.  Run
`python -B prefix_scale.py`.

### Exact dual certificates for polytope optima

For any chosen root at its maximizing contact law, the finite linear
program also has a direct exact dual certificate.  Let k be the fixed
prefix length, μ the fixed moment vector, and write every polytope
constraint as g_j(t) ≥ 0.  The routine returns a vector y of length k
and multipliers λ_j ≥ 0 supported on active constraints such that at
every outside grid node x,

    y_0 + y_1 x + ... + y_{k-1} x^(k-1) - sum_j λ_j g_j(x) ≥ cost(x).

For any feasible law, the expectation of each g_j is g_j(t) ≥ 0.
Taking expectations therefore gives

    load ≤ y · μ - sum_j λ_j g_j(t) ≤ y · μ.

At the contact law the support equations hold with equality and every
selected constraint is active at its peak, so the bound y · μ equals
the attained load and the scale is sharp.  `polytope_dual_certificate`
finds such a certificate by solving the square support system for every
possible active subset of size equal to the number of free moments,
then checking nonnegativity, pointwise majorization on all outside
nodes, and equality of the dual bound with the primal load.

All 41 three-moment certificates and all 6 four-moment certificates in
the regressions pass these exact checks.  The routine can certify any
root in the envelope map, not only the limiting root.  The dual view gives an
independent algebraic certificate for the Python vertex enumeration.
Lean's `constraint_moment_nonneg` and `dual_majorant_bound` prove the
general finite expectation inequality for any nonnegative multiplier
list, while `intervalPoly_boundList` covers the coordinate-interval
special case.

### Complementary slackness from equality in a dual bound

The dual certificate also controls every measure attaining its bound.
Write gap(x) = poly(x) - cost(x), where poly includes the subtracted
nonnegative constraint combination.  If gap is nonnegative on the
grid, all weights are nonnegative, and the expected cost equals the
expected poly value, then every positive-weight node has gap zero.
Indeed the weighted gaps sum to zero and each term is nonnegative.
Lean proves this as `moment_zero_terms` and `moment_eq_gap_zero`.

`polytope_dual_slack` returns these exact gaps at every outside node
for any selected root.  `verify_general_polytopes` checks that every
certified contact has zero gap on its positive support, that all
off-support gaps are nonnegative, and counts certificates whose gaps
are strictly positive at every off-support node.  In those strict
cases any attaining law must be supported on the certified support.

Cancelling the nonzero factors turns the product equalities into
stronger statements.  A nonzero mass must lie at zero dual slack, and
a nonzero multiplier must have zero constraint expectation.  Lean's
`dual_tightness_support` records both implications directly.

`certify_unique_support` adds an exact uniqueness certificate.  In
the strict-gap case, any attaining law uses only the certified
support.  Its fixed moments and every constraint with a positive
dual multiplier are linear equations on the supported weights.  If
their coefficient matrix has full column rank, the weights are unique,
so the reported contact law is the only attaining law.  The regression checks all 41
strict supports from the three-moment polytope cases and all 6 from
the general-polytope cases. All 47 are unique, with full rank on every
support.

## Sharp ratio gaps after an arbitrary chain

Let W(x) be the product of m factors N_i-x with N_i > p², allowing
repetitions. Fix d = m+2 moments starting at degree zero and assume
positive mass. Write A,B,C for the first three moments after weighting
by W. A and B are fixed since their integrands have degree below d.
For any two feasible distributions let Δ denote their difference
in the indicated quantity. The leading term of x²W gives

    ΔC = (-1)^m ΔF_d
    Δ(AC-B²) = A (-1)^m ΔF_d.

For a further H > p² the drop in mean is

    G = B/A - (HB-C)/(HA-B) = (AC-B²)/(A(HA-B)).

Both denominators are positive by pointwise positivity. Thus the exact
width of G is the width of F_d divided by HA-B. The minimizing witness
for F_d minimizes G for even m and maximizes it for odd m. This holds
simultaneously for every choice of exterior adjustments of that length.
Lean proves the difference identities in tilt_difference and
determinant_transport over commutative rings, without positivity or
division. The ratio conclusion uses the positivity argument above.

For the same two distributions and Z(H) as before,

    Δ sum w_j W(x_j)/(H-x_j) = W(H) ΔZ(H).

Indeed (N-x)/(H-x) = 1 + (N-H)/(H-x). Each step eliminates a
matched mass and leaves one fewer matching condition. This needs
only m matching moments and is formalized in inverse_transport.
Taking the adjustments to be the d facet roots instead (the identity
does not require exterior adjustments) cancels the common factor
(-1)^d on both sides and yields

    Q(H) (Z_w(H)-Z_v(H)) = sum w_j Q(x_j)/(H-x_j)

for the corresponding root witness v. Hence Z has the same unique
extremizers as F_d. For the adjusted sum they switch roles whenever
H crosses a pole of odd multiplicity. At any pole the sum is fixed.
For fixed W,H the joint range of G and the adjusted sum lies in the
rectangle given by their individual intervals and contains the entire
diagonal joining the two witness values, by linearity on mixtures.

Run `python moment_envelope.py` to check chain_envelopes on the
positive-mass binary sweep with d >= 2. The tests compare the direct
difference of means and reciprocal sums with both witnesses, check
the two width formulas, and replace one adjustment by H to force
cancellation whenever m > 0.

## Exact joint range of the gap and tilted reciprocal

Keep d = m+2, the prescribed moments, W and H as above. Write Y for
the tilted reciprocal sum and K = W(H). Choose any feasible anchor
w₀ and write Δ for the difference from it. The two transport laws give

    F_d = F_d(w₀) + (-1)^m (HA-B) ΔG
    Z   = Z(w₀) + ΔY/K                         (K ≠ 0).

When K = 0 the joint set is just the full gap interval at Y = Y(w₀).
Otherwise the following construction decides joint feasibility and
gives the sharp bounds along both coordinate directions.

* Fix G. Append the recovered F_d to the prescribed moments. The two
  order d+1 witnesses bound Z by the exterior pole identity. Evaluate
  Y on these witnesses, reversing their order when K < 0.
* Fix Y. Put u_j = w_j/(H-x_j) and denote its moments by L_k. Compute

      L_0 = Z,     L_(k+1) = H L_k - F_k     (0 ≤ k < d).

  This gives a bijection onto the nonnegative measures with these
  d+1 moments. Indeed multiplying back by H-x recovers every prescribed
  moment and the required reciprocal sum. Now F_d = H L_d - L_(d+1).
  The lower lifted witness maximizes G for even m and minimizes it
  for odd m. The gap width is the width of L_(d+1) divided by HA-B.

First check the fixed coordinate against its marginal interval. For
a constant coordinate the other interval survives intact. For either
endpoint of a nonconstant coordinate the unique marginal witness
settles the slice. This also handles d = p without requesting p+1
roots. In every case mixtures of the two answers attain the whole
slice because A and B are fixed. The joint result concerns the relaxed
weight problem, subject to the same analytic caveat as before.

### Direct half-plane description

For K ≠ 0 and p ≥ d+2, compute L_0 through L_(d+1) by the recurrence,
including the recovered F_d in its last step. All entries are affine
in (G,Y). For each set of d+1 distinct grid roots form its monic
polynomial Q(x) = sum c_k x^k. For each sign s with s Q ≥ 0 on the
grid impose

    s sum c_k L_k ≥ 0.

These inequalities suffice. The cone spanned by (1,x,...,x^(d+1))
is full dimensional by Vandermonde. Each facet contains d+1 independent
rays and its defining polynomial therefore has exactly those d+1
roots. Hence the list includes all facet inequalities. Membership
produces nonnegative lifted weights, which multiply back as above.
For p = d+1 the original feasible set has dimension at most one and
the diagonal segment from the marginal witnesses is already exact.

Lean proves the recurrence, matching equivalence and determinant sign
transfer in `lift_step`, `lift_matching` and `determinant_slice`.
The cone argument and positive rescaling are on paper. Run
`python moment_envelope.py` for the exact `chain_slice` checks.
The independent test enumerates all d-column bases by row reduction
for positive source weights j/3 through p = 7. Every vertex occurs
because a dependent positive support allows a two-sided perturbation.
Intersecting all projected vertex pairs with the requested line
includes every boundary crossing. The test compares both extrema,
checks the returned original weights, and rejects out-of-range inputs.

### Several reciprocal constraints, including repeated poles

Fix F_0 through F_(d-1), d ≥ 1. For poles H_i > p² let
D_i(x) = ∏_{j=1}^i (H_j-x), D_0 = 1. Prescribe the prefix masses
Z_i = ∑ w_x/D_i(x) for 1 ≤ i ≤ r. Equal poles give successive
inverse powers. For distinct poles these data are equivalent to
ordinary reciprocal observations at those poles by triangular partial
fractions. The coefficient of 1/(H_i-x) in 1/D_i is 1/D_(i-1)(H_i),
which never vanishes in the distinct case.

Start with L^(0) = F. At stage i compute

    L^(i)_0 = Z_i
    L^(i)_(k+1) = H_i L^(i)_k - L^(i-1)_k    (0 ≤ k < d+i-1).

This characterizes feasibility exactly. The final row is the moment
vector of u_x = w_x/D_r(x). Conversely any nonnegative realization
of that row gives w_x = D_r(x) u_x. Multiplying back one factor at a
time recovers every earlier row, including its prescribed mass.
Positivity of the factors preserves support in both directions.

For two feasible solutions write Δ for their difference. Applying
the same recurrence at the first free index at each stage gives

    ΔF_d = (-1)^r ΔL^(r)_(d+r).

Thus the signed facet witnesses of the final row bound F_d sharply,
in reversed order for odd r. Their mixtures fill the interval.
Once d+r ≥ p the first p entries determine u by Vandermonde
inversion. Check every excess entry against this unique candidate
since an inconsistent extra observation can leave the first p
entries feasible.

Lean's prefix_matching and prefix_difference use the reversed pole
list and f = 1/D_r on the support. They prove the matching and
difference identities over a commutative ring for arbitrary f.
The positive rescaling and facet existence arguments remain on paper.

The prefix_envelope routine takes (pole, Z_i) pairs in forward order.
verify_prefixes solves the original rational equations independently
on each basis for p = 3 through 7 with dense and sparse inputs.
All square bases through d+r ≤ p are invertible. Multiplying each
column by D_r gives evaluation of D_r/D_i for i ≥ 1 and x^k D_r
for 0 ≤ k < d, one polynomial of each degree from 0 to d+r-1.
The same argument applies to leading minors during elimination.

### Sharp prediction at new and repeated poles

One pair of witnesses suffices for a whole family of queries. Write
D = D_r, n = d+r and let H > p² occur m times among the observed
poles. For 1 ≤ k ≤ m+1 consider C_k(H) = ∑ w_x/(H-x)^k.
Cancel k-1 factors H-x from D to form B. In lifted coordinates
the observable is B(x)/(H-x). Its polynomial part
(B(x)-B(H))/(H-x) has degree below n, so only B(H) times the
lifted reciprocal can vary.

For n ≤ p take either lifted facet witness v and its monic nodal
polynomial A of degree n. For any feasible lifted weights u,

    C_k(H; Du) - C_k(H; Dv)
      = B(H)/A(H) ∑ u_x A(x)/(H-x).

Indeed, subtract B(H)A(x)/A(H) from B(x) before dividing by H-x.
The quotient is polynomial of degree below n and v kills the
residual. Lean's prefix_resolvent_error proves the cross-multiplied
identity with f = 1/D, g = 1/(H-x) and qs the uncancelled factors.
Its root product uses the opposite convention on both sides.

Since A(H) > 0, the lifted lower facet minimizes the query when
B(H) > 0 and maximizes it when B(H) < 0. At nonzero B(H), equality
forces support on the roots and hence uniqueness by Vandermonde.
For k ≤ m the query is fixed. For k = m+1 the sign counts only
strictly smaller poles, with multiplicity. In particular a fresh
simple query swaps witnesses across odd multiplicities only.
Relative to increasing ordinary F_d the ordering factor is
(-1)^r B(H). For n > p the unique feasible solution handles all
queries. Each marginal interval is filled by mixing the witnesses,
with no claim of independent choices across different queries.

The batch routine prefix_resolvents takes (H, k) pairs. The prefix
tests compare direct evaluations on all feasible bases with both
reported endpoints for fresh poles and every supported repeated order.

### Conditioning on raw reciprocal measurements

The marginal bounds give a sequential test for joint feasibility.
At each step take any feasible reference weights v for the current
constraints. Suppose H has multiplicity m in D and the new observation
is C_{m+1}(H) = t. Write B(x) = D(x)/(H-x)^m and

    Z(w) = sum w_x / (D(x)(H-x)).

Then the next prefix mass is determined exactly by

    Z(w) = Z(v) + (t - C_{m+1}(H; v)) / B(H).

Indeed the difference C_{m+1} - B(H) Z integrates the polynomial
(B(x)-B(H))/(H-x) against w/D. Its degree is below d+r, so this
difference is constant on the current feasible set. All factors at H
were removed, hence B(H) is nonzero even for repeated observations.
The conversion is independent of v and reversible. Lean's
`condition_inverse` proves the equivalence of matching the new observable
and matching the first n+1 powers after division, assuming the first n
lifted powers agree. Use n = d+r and qs the factors of B.

Call `condition_prefix(p, data, constraints, observations)` with triples
(H, order, t), then pass its output as constraints to `prefix_resolvents`.
Processing each pole in consecutive orders makes the conversion triangular.
Previously fixed orders only require a consistency check. A skipped order
is unsupported. Each successful step preserves exactly the original
feasible set intersected with the new equation, so any interleaving
respecting these orders gives identical final bounds. After d+r reaches p
all further measurements are consistency checks.

For example, fix unit mass and mean 4 on 1,4,9. At H = 10 the minimum
reciprocal is 1/6, attained only by unit mass at 4 by strict convexity.
This forces the reciprocal at 12 to be 1/8. The marginal maximum at 12
is 2/11, attained by masses 5/8 and 3/8 at 1 and 9. Thus these two
marginal endpoints cannot occur together.

`verify_conditioning` checks interleaved poles and repeated orders on
grids of size 4 through 8. The independent elimination uses raw reciprocal
rows. Its leading minors are nonsingular because each initial segment
contains complete lower orders at every included pole. Clearing denominators
gives polynomials of degree below the row count, independent by uniqueness
of partial fractions, hence a basis on any equally sized node set.

## Minimum-degree infeasibility certificates

For a nonempty list of ordinary moments starting at degree zero,
`separate_moments(p, data)` returns None for feasible data. Otherwise
it returns a sign s and roots a encoding P(x) = s product (a-x).
The independent `check_separator` tests P on every square and evaluates
the claimed integral by replacing each row m with the shorter row
a m_k - m_{k+1} for each root in turn. The last scalar times s must
be negative. Lean's `rootValue_eq` proves the recurrence and
`root_separator` proves soundness. Take f = 1 for ordinary moments
or f = 1/D for the lifted moments above when D is positive on the grid.

For example, (1,2,4) passes the continuous variance test with equality.
On any square grid with p >= 2, (1-x)(4-x) is nonnegative but its
claimed integral is 4 - 5*2 + 4 = -2. The first two entries alone are
realized by masses 2/3 and 1/3 at 1 and 4, so degree two is necessary.

To prove completeness, start with mass, using P = 1 if it is negative.
Given feasible entries through degree d-1, compare entry d to the sharp
interval from the two facet witnesses. Every intermediate value is
feasible by convex mixing. For a violation use the corresponding monic
root product for a lower violation and its negative for an upper one.
It is nonnegative on the grid and integrates to zero on that witness.
Since lower entries agree, its claimed integral is exactly the signed
difference at degree d. For d >= p the first p entries determine a
unique distribution by Vandermonde inversion. Use the full grid product
times x^(d-p), choosing either sign as needed. This vanishes everywhere
on the grid. In every case no smaller degree can separate, since the
previous prefix has a witness. This completeness argument uses the
facet result above and remains on paper.

`verify_separation` compares against exact elimination through p = 5,
checks rejection of reversed signs and tests both directions of a late
inconsistency after two redundant moments.

## Checking minimality without enumerating facets

`certify_moments` returns a certificate and a vector of nonnegative
weights. With no separator the weights realize every entry, by mixing
the final two endpoint distributions (either one suffices at zero width).
For a degree d separator the violated endpoint itself realizes entries
0 through d-1. This includes the empty prefix for negative mass.

`check_moment_result` recomputes those entries and checks the separator
directly. Every polynomial of degree below d integrates exactly against
the supplied weights, so none that is nonnegative on the grid can have
negative claimed integral. For (1,2,4,8), both (1-x)(4-x) and its product
with x separate. Only the quadratic admits the required prefix witness.

Lean's `rootValue_difference` proves that agreement below degree d
leaves precisely (-1)^d times the discrepancy at d for any d roots.
`minimum_root_separator` applies this to an annihilating witness and
excludes every shorter signed root product. Grid nonnegativity of the
chosen product is checked separately, as required by `root_separator`.
Existence of the facet witnesses remains outside the formal proof.

## Extending a full grid prefix

Let G(x) = product over grid nodes a of (x-a), with ascending coefficients
c_0,...,c_p and c_p = 1. For a candidate sequence m, form

    E_n = sum_{j=0}^p c_j m_{n+j}.

Every grid measure gives E_n = 0 by integrating x^n G(x). Conversely,
given weights matching the first p entries, suppose the first nonzero
residual occurs at n. Induction through the earlier windows gives agreement
through degree n+p-1, since the newest entry has coefficient one. Thus E_n
is exactly the observed minus predicted moment at degree n+p. Multiplying
x^n G(x) by the opposite sign of E_n gives a minimum degree separator.
The checker uses factors (a-x), so the stored sign also includes (-1)^(n+p).

Lean proves both implications for any finite observation length in
`grid_extension`, using `grid_recurrence` for necessity. The grid list may
contain repeated nodes and the witness may have signed weights and an
arbitrary density. Only the minimality argument needs positivity. The
theorem assumes the initial matching witness. The construction below
supplies it for distinct nodes over a field.

For L >= p entries, `certify_moments` first tries interpolation on all p
nodes. With nonnegative weights this takes O(p^2 + p(L-p)) rational
operations including the recurrence checks, ignoring operand bit lengths.
Negative weights trigger the shorter prefix search because an earlier
degree may already separate. For example, on three nodes the data (1,0,0)
already violate the degree-one lower bound. Zero roots in a late certificate
are checked by shifting the input window, independently of the solver's
coefficient calculation.

## Constructing the signed witness

For a first node a, form the p-1 differences b_k = m_{k+1} - a m_k.
The contribution from a disappears. Every remaining weight at x becomes
(x-a) times its original value. Recursively solve for those scaled weights,
divide each by x-a, then assign the remaining mass to a. Distinctness is
used precisely at division. Agreement at degree zero holds by construction.
The difference equation propagates agreement one degree at a time, as
formalized in `recover_prefix` using `tower_step`.

Combining this with `grid_extension`, `signed_grid_test` characterizes
realizability by field-valued weights for every finite length L. When L < p
the window condition is vacuous and any completion to p entries gives a
witness. For L >= p, Lean's
`recover_unique` proves that every matching list in the prescribed node
order is exactly the recovered list. Induction on length permits changing
the tail weights before invoking the induction hypothesis. Dividing the
scaled tail back and using the mass equation then fixes the entire list.

Consequently `constrained_grid_test` reduces existence subject to any
predicate P to the window equations and P on the recovered list. For
nonnegative measures use P asserting every mass is nonnegative, padding
absent nodes with zero. The length hypothesis matters. On nodes 1,4
the mass 1 admits nonnegative solutions, yet completing the first moment
with 0 gives weights 4/3 and -1/3.

Python's `recover_weights` saves only the first entry of each difference
row and undoes the shifts in reverse order. This uses O(p) working space
and O(p^2) field operations. The full-grid feasibility path uses this
inversion, while facet search retains the independent Lagrange formula.

## Direct separation on a specified grid

For L >= p observations on p distinct rational nodes (in any order), `certify_full_grid`
returns the signed prefix weights and either no obstruction or a polynomial
certificate. If weight i is negative, take

    B(x) = product over j != i of (x_j - x).

Orient B by the sign of B(x_i). The oriented polynomial vanishes at every
other node and its observed integral is w_i |B(x_i)| < 0, since degree
p-1 only uses the matched prefix. Together with the recurrence obstruction
this gives a complete test in O(pL) rational operations. The coordinate
certificate can exceed the minimum separating degree. On the square grid
`certify_moments` retains the shorter prefix search in this case.

Run `python moment_envelope.py` for 3276 additional cases on unsorted
rational grids through six nodes, including zero. The sweep recovers each
signed input, perturbs the final observation in both directions, and
checks each separator and its sign reversal with `check_grid_separator`.

## One missing observation on a specified grid

Take p distinct nodes and observations of degrees 0 through p-1 with
degree j missing. Lean's `missing_moment_test` reduces existence with
any predicate P on the ordered mass list to existence of a scalar t.
Recover u with the hole filled by 0 and v with it filled by 1. By
`mixMass_spec`, the weights

    w(t) = u + t (v-u)

match the known data and give moment t at j. Conversely, insert the
actual j-th moment of any solution and apply `recover_unique` to both
lists. This argument works over a field without an order.

For rational nonnegative weights, `missing_interval(nodes, data)` takes
one None in the data. Write b = v-u. Each positive b_i gives a lower
bound -u_i/b_i and each negative b_i an upper bound. Intersecting them
gives sharp endpoints with witnesses, including coincident endpoints.
For example, on (-1,0,1) with mass 1 and second moment 1/2 the weights
are (1/4-t/2, 1/2, 1/4+t/2), so the first moment ranges from -1/2 to
1/2. If mass is missing on a grid containing zero, arbitrary extra mass
at zero explains the unbounded upper endpoint whenever feasible.

To certify an empty interval let C_i be the cardinal polynomial equal
to one at node i and zero at all others. Its integral is u_i + b_i t
by signed recovery, so its degree-j coefficient is b_i. A fixed negative
weight gives the separator C_i directly. Otherwise take an active lower
index i and upper index h with lower bound L exceeding upper bound U.
Then

    C_i / b_i - C_h / b_h

is nonnegative on the grid, has zero degree-j coefficient, and integrates
to U-L < 0. If j = p-1 the leading terms cancel, leaving a polynomial
of degree p-2 vanishing at all nodes except i and h. For interior holes
the coefficient representation allows the highest degree to remain.
Two inversions and at most two cardinal products cost O(p^2) rational
operations and O(p) working space.

The ordered interval and separator arguments are implemented in Python.
`verify_missing` tests every hole for signed ternary masses through five
nodes. It verifies finite endpoint sharpness by finding a zero mass
whose cardinal coefficient forces it negative in the outward direction.

## One erased observation in a longer record

Let p be the number of distinct nodes and L ≥ p the record length.
Write G(X) = ∏(X-x_i) and set the erased entry j to zero in the
functional F on polynomials of degree below L. Restoring it to t
changes F(H) to F(H) + t [X^j]H. Test nonnegativity on

* all p cardinal polynomials, and
* both signs of X^n G for 0 ≤ n < L-p.

This list is sufficient. The first p entries give unique signed masses
by interpolation, and the cardinal tests make them nonnegative. The
remaining tests force equality on every shifted G. Since G is monic,
each equality determines the next entry from the preceding p, so the
masses match the entire record by induction. Lean's rootValue uses
(-1)^p G, which gives the same equations. The theorem
extended_missing_test proves the reduction over any field with an
arbitrary predicate on recovered weights.

A window with nonzero coefficient at j forces a singleton or rejection.
If every window misses j or has zero coefficient there, the windows
only check consistency. For example, on (-1,1), (1,?,1) still permits
[-1,1] since G = X²-1. Adding a fourth entry 1/3 forces t = 1/3.
On the same grid (1,?,1,2) fails because the forced first moment
exceeds the mass. The separator 1-X³ integrates to -1 and is
nonnegative at both nodes.

For conflicting tests a+bt and c+dt with b positive and d negative,
multiply by -d and b respectively. The sum bc-da is negative and the
unknown disappears. Lean's incompatible_bounds proves this obstruction
without division. Python constructs the corresponding polynomial only
on rejection, retaining just the active indices and slopes while
scanning. The cost is O(pL) rational operations and O(L) space.
verify_extended_missing checks all pairs of erased and incremented
positions on four grids for binary input masses at two record lengths.
Coincident positions give uncorrupted records.

## Projecting two erased observations

For holes i < j, write s and t for the entries in that order.
The theorem two_missing_test reduces existence to the recovered weights
and affine recurrence equations on this plane. For nonnegative weights,
two_missing_interval returns the exact projection onto s, with a lift
(t, weights) at each finite endpoint, or a separating polynomial.

Write each polynomial test as a + bs + ct ≥ 0. Here a pairs the
polynomial with the known entries, and b and c are its coefficients
at the two holes. There are two elimination cases.

* If a recurrence has c ≠ 0, normalize it to c = 1. Subtract the
  appropriate multiple of this polynomial from each other test.
  This preserves grid values because the recurrence vanishes there.
  The theorem project_pivot proves equivalence for any family of
  inequalities, using the unique lift t = -(a + bs).
* Otherwise keep the tests with c = 0 and divide each remaining
  test by |c|. Add each positive-slope test to each negative-slope
  test. The theorem project_pair proves necessity without division.
  For sufficiency, fix s satisfying the projected tests. Each lower
  bound on t is at most each upper bound. Choose the greatest lower
  bound in the finite list, or the least upper bound if there are
  only upper bounds, or zero if both lists are empty.

The resulting tests involve only s. A negative constant or a sum
of conflicting normalized bounds gives a polynomial nonnegative on
the grid with both missing coefficients zero and negative observed
pairing. On success, the one-hole solver lifts the endpoints. At least
one bound exists in each lifting problem because the test polynomials
span all polynomials of degree below L (cardinals span the prefix
and shifted monic grid polynomials supply successive leading terms).

For example, on (-1,0,1) with record (1,?,?), the constraints are
|s| ≤ t ≤ 1. Projection gives [-1,1]. Adding a third moment of 0
forces s = 0 while every t in [0,1] remains possible. Thus a unique
projected value need not determine the weights.

The dense implementation stores O(L²) coefficients. Only cardinal
tests can require pairing in the second case, so projection takes
O(L² + Lp²) rational operations after constructing the tests.
verify_two_missing checks endpoint moments and signs, probes just
outside finite bounds, and evaluates rejection polynomials directly.

## Certifying the entire projection

The Lean theorem `project_normalized` proves the converse needed in
the no-pivot case, together with necessity. At fixed s, store the
constant parts of the normalized tests in three lists. Start with
a common lower bound of the negative-slope constants (zero for an
empty list). For each positive-slope constant a, raise t to -a if
needed. Every previous lower constraint survives, and a+b ≥ 0 for
each negative-slope constant b ensures the new t still satisfies t ≤ b.
This step needs no division and works over a linearly ordered ring.

`certify_two_missing` retains the projected polynomials that attain
the strongest bounds. The original `two_missing_interval` interface
discards these extra proofs on success. To verify the full answer,
pass the new result to `check_two_missing`. Its checks use only direct
evaluation and weighted sums.

* At a finite endpoint u, the proof polynomial is nonnegative on
  the nodes, has coefficients (ε,0) at (i,j), and pairs to zero
  with the lifted record. Here ε is +1 on the left and -1 on the
  right. For any completion its pairing is therefore ε(s-u) ≥ 0.
  The supplied weights prove attainment. Convex combinations of
  the two lifts fill a bounded interval, including a singleton.
* For an infinite end, set the known entries to zero and s to -ε.
  The projected constant tests now vanish and every remaining slope
  has the required sign because the corresponding bound was absent.
  Lifting gives nonnegative weights with zero observed moments and
  unit movement in the requested direction. Adding any nonnegative
  multiple to the opposite lift fills the half-line.
* There is always a finite end on success. If i = 0, total mass
  is nonnegative. Otherwise the observed mass M bounds |s| by
  M times the largest absolute i-th power on the grid.
* On failure the checker requires a grid-nonnegative polynomial with
  both erased coefficients zero and strictly negative pairing.

Each answer uses O(L+p) rational numbers and costs O(Lp) arithmetic
operations to check by successive powers (the script evaluates powers
directly). For example, on (-1,1) with both entries erased, the
constant polynomial 1 certifies the lower endpoint zero and weights
(1,0) give a ray with moments (1,-1).

## Projecting an arbitrary set of erasures

For a record of length L ≥ p on p distinct nodes, use
`certify_missing_grid(nodes, data, target)` with any erased index as
target (defaulting to the first). Its finite endpoints contain all
erased values in increasing index order, followed by weights in node
order. The two-erasure API retains its original format.

Start with the shifted grid equations and Lagrange weight inequalities
above. Keep equations separate. Eliminate each non-target hole j in
descending order. If an equation has nonzero j coefficient, normalize
it to one and subtract multiples from every remaining row. This
preserves evaluations on the grid since the equation vanishes there.
Otherwise fix the surviving variables temporarily. Write two rows as
a + bt ≥ 0 and c + dt ≥ 0 with b > 0 > d. Compatibility is exactly

    bc - da ≥ 0.

Lean's `project_rows` proves sufficiency and necessity for a finite
list over an ordered field, including zero slopes and empty lists.
For sufficiency, insert a row into a feasible system. If the old point
violates it, move to its root. Rows of like sign improve and the pair
tests protect every opposite slope. Python divides each pair test by
-bd, so it can add the normalized polynomials directly. Each remains
nonnegative on the grid. Pair counts can grow quadratically per step,
so this method is intended for modest numbers of holes.

Reverse the saved steps to lift an endpoint. An equation fixes the
slot uniquely. Otherwise take the greatest lower bound, or the least
upper bound when only upper bounds exist, or zero if unconstrained.
Square inversion now recovers the weights. Homogenizing the known
entries gives the same construction for unit rays.

The full line requires extra care. On (-1, 1) with all slots
erased, the first moment is unrestricted. More generally, both rays may coexist with nonzero
observations. For example on (-2, -1, 1, 2), fixing the first moment
at 2 permits arbitrary third moment. The weights (0, 0, 2, 0) give
third moment 2. Adding (1, 0, 2, 0) or (0, 2, 0, 1) preserves the
first moment and changes the third by -6 or 6. Two rays alone would
also pass homogeneous tests for inconsistent observations. Thus
`check_missing_grid` requires an additional weight vector realizing
the observations at target zero for a full line. Adding a scaled ray
to that anchor realizes every requested value.

For the independent vertex check on positive nodes, any d observed
powers on d nodes form an invertible matrix. A nonzero combination
of d monomials has at most d-1 distinct positive roots by Descartes'
rule of signs. The first d' ≤ d columns likewise have full rank
using any d' rows. Thus Gaussian elimination needs no row exchanges,
and enumerating d-element bases includes degenerate vertices. One
observed power bounds every weight on a positive grid, so both extrema
are attained at vertices whenever the system is feasible.

## Sharp bounds for a grid observable

Pass 'payoff=f' to both certify_missing_grid and check_missing_grid,
where f lists arbitrary rational values in node order. The last
coordinate before the weights is y = sum_j w_j f_j, with no division
by mass. Keep at least p moment slots, padding with None if necessary.

Let L_j denote the Lagrange cardinal polynomials. Append the equation

    y - sum_j f_j <L_j,m> = 0

instead of extending the power recurrence to this coordinate. Since
<L_j,m> is the recovered weight, this extension is bijective even
when the observations leave the mass unbounded. Eliminate every
missing power. A finite lower certificate has last coefficient +1,
so its grid inequality is f - g >= 0 for g in the span of observed
powers. For the upper bound the sign reverses. The checker evaluates
the supplied f directly. Lean's payoff_contact shows that equality
forces every positive weight onto a contact node and conversely.
Consequently a single optimal certificate restricts *all* optimizers.

For example take nodes (1,4,9,16), record (1,6,54,None) and payoff
(0,0,1,1). The exact tail mass lies in [1/5,3/5]. The minorant and
majorant respectively are

    g(x) = -7/5 + 5x/12 - x^2/60
    h(x) = -1/5 + 5x/24 - x^2/120.

On the grid f-g is nonzero only at 1 and h-f only at 4. Each
remaining triple has an invertible Vandermonde matrix, so both
extremizers are unique. In grid order they are (0,4/5,2/35,1/7)
and (2/5,0,4/7,1/35). Their mixtures fill the interval.

## Distance to an exposed optimizer

For the tail example above, if the observed tail is y, the exact L1
distance from the lower optimizer is (32/7)(y - 1/5). From the upper
optimizer it is (32/7)(3/5 - y). Indeed the feasible segment has
endpoint distance 64/35 and payoff length 2/5.

More generally, call payoff_stability(nodes, data, f, result, upper=False)
with a checked payoff result. Orient the dual slack s to be nonnegative
on the grid. Let T be its zero set of size d. Assume powers 0 through
d-1 are recorded. The optimizer u is unique since it lives on T and
these moments invert there. At each exterior node j compute

    D_j = e_j - sum_{i in T} L_i(x_j) e_i,

where L_i are cardinal polynomials on T alone. For every feasible w,

    w - u = sum_{j outside T} w_j D_j,
    |y(w) - y(u)| = sum_{j outside T} w_j s_j.

The first identity follows by matching exterior entries and inverting
the first d moments of the residual on T. The second uses all recorded
powers in the dual. Hence the L1 error is at most C times the payoff
gap, with C = max_j ||D_j||_1 / s_j (empty maximum zero).

Lean's optimizer_stability proves the scalar transfer step. Take a
to be the coordinatewise sign of w-u and p its interpolant on T.
Their difference at j is the pairing of a with D_j, bounded above by
C s_j. The expectation of p is fixed and a agrees with p on u.
The interpolation and choice of signs here are mathematical arguments
outside that Lean lemma.

Python also tries a positive step from u in each maximizing direction.
It checks extra observed powers and stops when a weight reaches zero.
A returned competitor certifies sharpness by equality. With only the
first d observations and strictly positive contact weights this always
works if there is an exterior node. Extra observations or zero contact
weights can obstruct the step, in which case C remains an upper bound.

## Exact stability with arbitrary observed powers

Run `python moment_envelope.py` for the full checks. The function
`sharp_payoff_stability` accepts the same endpoint certificate as
`payoff_stability`. It measures distance to the particular returned
optimizer u. It works even without mass normalization.

Let A contain just the observed power rows. A circuit is a nonzero
kernel vector with inclusion-minimal support, unique on that support
up to scaling (otherwise eliminate one coordinate). Its support has
size at most rank(A)+1. Consider both signs, retaining directions c
with c_i >= 0 wherever u_i = 0. These are precisely the circuits
admitting a positive step from u. Take the smallest u_i/(-c_i) over
negative coordinates, or one if there are none. Write g for the payoff
at a lower endpoint and its negative at an upper endpoint. Optimality
implies g.c >= 0 by testing that step.

The least nonnegative constant is

    max_c ||c||_1 / (g.c).

An empty maximum gives zero. A zero denominator gives infinity, encoded
as None with a distinct optimal witness. Each term is necessary by
the positive step, which also realizes the maximum when finite and
nonempty.

For sufficiency let v = w-u for any feasible w. If nonzero, choose a
nonzero kernel vector c of smallest support among vectors supported
inside supp(v) and agreeing in sign with v on their own support.
Such a vector exists since v qualifies. It is a circuit. Indeed, for
a kernel vector on a strictly smaller subset of supp(c), choose its
sign so at least one entry agrees with c. Subtract the largest multiple
preserving all weak signs. This kills an entry and leaves a nonzero
vector, contradicting minimality. Now subtract from v the largest
sign-preserving multiple of c and repeat on the residual. Support
shrinks each time. All selected circuits pass the zero-coordinate
test at u and there is no cancellation, so lengths and costs both
add with the same positive coefficients. Applying the maximum bound
termwise proves the claim, including for unbounded feasible sets.

Lean proves the weighted summation and sharpness implications in
`direction_bound` and `sharp_step`. Enumeration is exponential.
For small normalized grids the tests independently maximize over
vertices. This comparison works because the norm is convex and the
oriented gap is affine, so a bound on vertices extends to their hull.

### Support induction and a constructive check

Fix the signs of v and absorb them into the columns of A. In these
coordinates x = |v| is a nonnegative kernel vector. Lean's
`circuit_induction` avoids choosing a minimal conformal vector.
If x is nonzero and not a circuit, take any nonzero kernel vector d
on a strict subset of its support. Flip d if necessary so it has a
positive entry. The lemma `blocking_step` produces the largest t > 0
with y = x - t d nonnegative. Then y loses a coordinate and remains
nonzero because d misses a positive coordinate of x. Apply the lemma
again, this time subtracting u y from x. Both y and z = x - u y have
strictly smaller support than x. The identity x = z + u y now gives
induction for any property closed under positive recombination.

In particular `circuit_slack` transfers nonnegativity of a linear
functional from circuits to the entire nonnegative kernel. For stability
use F(x) = C times the sign-adjusted cost minus the sum of coordinates.
Every subdirection stays feasible for a short step from the optimizer
because the fixed signs allow only increases at its zero coordinates.
The Lean theorem
`signed_circuit_bound` now derives both closure and linearity for
arbitrary lists of columns and families of rows. Use A(k,i) = node_i^k,
σ_i = sign(v_i) (choose +1 at zeros), x_i = |v_i| and f equal to the
oriented payoff. The caller supplies the factorization and the tests
on minimal supports. The theorem does not verify Python elimination.

### Finding one conformal circuit without enumerating supports

For `conformal_decomposition`, start with y equal to the residual.
Reduce active columns in index order, tracking coefficients d with
current reduced column equal to -A d. The first zero column gives a
relation with final coefficient -1. Earlier columns are independent,
so deleting zero coefficients leaves a circuit. If this circuit covers
all active coordinates, the kernel there is one-dimensional and y
itself gives the desired orientation.

Otherwise take the smallest positive y_i/d_i over nonzero d_i, or
the largest negative ratio if there are no positive ratios. Subtract
this multiple of d from y. No sign crosses zero, at least one entry
vanishes and a coordinate outside the circuit survives. Repeat on
this smaller support. Only the resulting conformal circuit is subtracted
from the original residual, at its maximal feasible scale.

In fact if S is the initial support, at most |S| - rank(A_S) pieces
are needed. Each outer step kills a coordinate where the extracted
kernel vector is nonzero, so imposing that zero cuts the restricted
kernel dimension by at least one. Each inner step also shrinks support.
This gives at most quadratically many prefix reductions in |S|, counting
exact arithmetic operations separately from their bit cost. Computing
the sharp constant over all directions still uses enumeration.

Tests compare each normalized piece against exhaustive circuits on
seven row selections over a signed five-node grid. A larger test uses
the alternating binomial coefficients of order 23, annihilating powers
0 through 9 by finite differences. Vandermonde independence forces
eleven entries per circuit and gives a bound of fourteen pieces.
Both tests check signed reconstruction and coordinatewise L1 additivity.


### Extreme rays at the optimizer

Let S be the occupied coordinates of u and Z its complement. A dependence
inside S permits steps in both directions. Optimality forces zero cost,
so one such line settles nonuniqueness.

Otherwise project the remaining columns modulo the span of A_S to get B.
The cone of feasible directions is linearly isomorphic to the nonnegative
kernel of B. Each z there lifts uniquely by solving A_S d_S = -A_Z z.
A minimal nonempty positive support T has restricted nullity one.
Otherwise subtract an independent relation, oriented to have a positive
entry, until a coordinate vanishes. Independence keeps the remainder
nonzero. Conversely a positive relation with restricted nullity one
spans an extreme ray since neither nonnegative summand can use additional
coordinates.

With m observed rows, |T| <= m-|S|+1. Hence `tangent_generators` reduces
S followed by T, requiring the first dependence to use all of T with
the same sign. Coefficients on S may vanish. A full basis needs just
|Z| candidate reductions after checking independence. Degenerate cases
can still cost exponential time.

Repeatedly subtract a minimal positive relation within the current
support at maximal scale. Each step removes a coordinate. Lifting the
resulting decomposition preserves sums but signs can cancel on S.
The triangle inequality suffices for the sharp bound,

    ||d||_1 <= sum_j ||d_j||_1 <= C sum_j g.d_j = C g.d.

Each lifted ray itself admits a positive step. Tests compare with minimal
entering supports from exhaustive circuits across 192 signed-grid cases
and check twelve lifts on a 24-node Vandermonde system.

### Exact payoff robustness

For finite positive C the largest closed sup norm ball of payoff errors
preserving optimality has radius 1/C. In minimization coordinates write
d = sigma*x with x nonnegative and signs in {1,-1}. For |e_i| <= r,

    C (g+e).d >= (1-Cr) ||d||_1.

Lean proves the coordinate sum in `box_loss`, the implication from the
stability bound in `robust_gap`, and attainment of the worst error
e = -r sigma in `box_attained`. The quotient argument remains on paper.
At r = 1/C the sharp competitor ties. Increasing r along the same
direction makes it win. Zero displacement coordinates may take zero
error. Reverse the error sign for maximization. An existing tie gives
radius zero by the same argument. A singleton admits arbitrary errors,
encoded by None in `payoff_radius`. The normalized endpoint tests
check the boundary error against every basic feasible point.

### Shared coefficient errors and persistent ties

Suppose the payoff changes by sum_j e_j B_j with |e_j| <= r.
For example B_j(i) = x_i^j models coefficient uncertainty in a
polynomial payoff. For a feasible displacement d from a minimizer u,
write h_j = B_j.d and H(d) = sum_j |h_j|. Then

    min_e (g + sum_j e_j B_j).d = g.d - r H(d).

Take e_j = -r sign(h_j). Cancellation occurs inside each dot product.
In particular adding any observed moment row to any mode leaves the
radius unchanged. For maximization negate the payoff and reverse the
witness errors. Lean's mode_pairing exchanges the two finite sums and
mode_robust_iff proves the exact closed-box criterion for one d, given
signed magnitudes of the responses.

For the whole fiber, minimize g.d/H(d) over tangent generators with
H(d) > 0. An empty minimum gives infinite radius. Indeed for each
fixed error the perturbed gap is linear, so checking generators suffices.
Conversely a violating generator can be scaled to a feasible step,
even on an unbounded ray. This also proves sharpness at radius zero.
The generator reduction uses the preceding paper argument.

For masses summing to one, payoff (0,0,3) ties on the first two
nodes. The single mode (1,1,-1) preserves that tie for every error,
but the third node joins it at e = 3/2 and wins beyond. The mode
(1,-1,0) instead gives radius zero. Thus nonuniqueness alone no
longer determines robustness. A returned zero coefficient vector
certifies a tie only. To break it at any positive radius, use the
response signs of the returned competitor as above.

Run python moment_envelope.py to reproduce verify_modes. It compares
mode_radius against all vertex and box-corner pairs on normalized
signed grids, checks identity modes against payoff_radius, and tests
invisible modes, persistent ties and a recession direction. The vertex
oracle assumes full row rank and skips singular column selections.

## Conserved mode errors

Use `mode_radius(..., balance=a)` to require a.e = 0 in addition to
|e_j| <= r. Signed, zero and redundant coefficients are allowed.
For a direction d let v_j = B_j.d. The exact unit support is

    H_a(v) = min_c sum_j |v_j - c a_j|.

Indeed, subtracting c a leaves the pairing with every balanced error
unchanged. For a_j nonzero take c to be a weighted median of v_j/a_j
with weights |a_j|. If all a_j vanish take c = 0. Set t_j equal to
the sign of the residual wherever it is nonzero. Write D for the
negative balance of these fixed entries and W for the total absolute
weight of the remaining entries. The fixed balance equals the weight
strictly above the median minus the weight strictly below it. Each
side has at most half the weight, hence |D| <= W. On free entries
take t_j = sign(a_j) D/W, or zero if W vanishes. This gives a.t = 0
and saturates every residual term, proving both attainment and
minimality. Sorting costs O(m log m) for m modes.

Lean's balanced_mode_iff proves the exact single-direction test given
the centered signed magnitudes and this unit witness. The median
construction above supplies the hypotheses. The same tangent generator
argument applies since each fixed balanced error still gives a linear
gap. Ignore zero support, including every response parallel to a.
Use -r t for minimization and r t for maximization at the critical
radius. At radius zero use any positive scale to exhibit failure.

For example, on nodes (1,4) fix mass one and minimize (0,3) with
modes (0,1) and (0,2). Independent errors give radius 1. Requiring
e_1 + 2 e_2 = 0 gives infinite radius. Requiring 2 e_1 + e_2 = 0
gives radius 2, with a tie at (1,-2). The fractional unit coordinate
shows why testing only balanced box corners can miss the obstruction.

The Python tests enumerate section vertices by fixing all but one
coordinate at box endpoints and solving the balance equation. Two
interior coordinates would admit a nonzero balanced displacement in
both directions. This oracle checks 3375 three-mode support problems
and, combined with moment vertices, both orientations of the radius
on the signed grids in verify_modes.

### Several simultaneous conservation equations

Pass rows with `mode_radius(..., balances=rows)`. The optional single
`balance` adds one more equation. Row reduction discards dependencies.
For a mode response v and remaining matrix A of rank k, the required
unit support is

    max {v.t : A t = 0, |t_j| <= 1} = min_c ||v - A^T c||_1.

Indeed every residual gives an upper bound by pairing with t. Equality
holds if t matches the sign at each nonzero residual coordinate.
Lean's `constrained_mode_iff` proves that such a pair gives the exact
robustness test for each direction, using the negative scaled witness
for necessity. The existence argument below is separate from Lean.

For k >= 2 try each invertible k-column subset I in increasing index
order within the subset. Write D = A_I^{-1} A. Interpolate on I,
giving residuals r_j = v_j - sum_i v_{I_i} D_{ij}. Set exterior t_j
to their signs. Break zeros by using v_j + epsilon^(j+1) throughout
the interpolation and taking the first nonzero coefficient. Solve
t_I = -D_out t_out. Accept if all entries have magnitude at most one.
This costs at most binomial(m,k) basis trials for m modes, without
enumerating exterior sign patterns. Rank one retains the median method.

To prove termination choose epsilon positive and small enough to
realize all these signs simultaneously. Each exterior polynomial has
a unique term epsilon^(j+1), so none vanishes. The perturbed dual
minimum exists by coercivity since A has full row rank. Choose a
minimizer maximizing the rank of columns with zero residual. If this
rank is below k, move in a nonzero direction orthogonal to these
columns. The objective is locally affine and hence constant until
another residual vanishes. Full rank ensures a crossing in at least
one direction, increasing the rank, a contradiction. Thus some basis
I is tight and every exterior residual is nonzero.

Use the basis residuals z as free local dual coordinates. The objective
change near zero is exactly

    ||z||_1 + z . (D_out t_out).

Testing both signs of each coordinate gives the required box bounds
on t_I. Removing the perturbation preserves signs wherever the original
residual was nonzero. Thus the returned witness attains the original
bound even in degenerate cases.

For example, fix mass one on (1,4) with payoff (0,5) and mode response
(0,0,3) for moving mass to 4. Impose 2t_1+t_3 = 3t_2-t_3 = 0.
The critical radius is 5/3 with error (5/6,-5/9,-5/3), tying both
nodes. Adding t_3 = 0 makes the radius infinite. `verify_sections`
checks both orientations with a redundant row and compares 1875
support evaluations with independent vertex enumeration using
nonnegative variables 1+t and 1-t.

## Asymmetric errors and one-sided constraints

Let K consist of balanced vectors At = 0 with l_j <= t_j <= h_j,
where l_j <= 0 <= h_j. Allow both endpoints to vanish. For a
competitor direction d with mode response v = Bd, the worst decrease
in a minimizing gap at radius r is r times support_K(-v). For a
maximizing gap it is r times support_K(v). The tangent generator
argument still applies by subadditivity and positive homogeneity.
In particular a nonzero response may have zero adverse effect.

For any multiplier c put z = v - A^T c. On K we have

    v.t = z.t <= sum_j max(l_j z_j, h_j z_j).

Equality holds precisely when every positive residual selects the
upper endpoint and every negative one selects the lower. Lean's
`interval_mode_iff` proves the minimizing version for a supplied
certificate, including attainment at r t and the converse for every
r >= 0. The following existence argument is on paper.

With one-sided bounds the dual objective need not be coercive.
Enlarge each interval to [l_j - eta, h_j + eta] for eta > 0.
The new objective dominates eta times the residual one-norm, so
after row reduction it is coercive. Use the same generic perturbation
of v as above, fixed independently of eta. The rank argument gives
a minimizing basis. In its local residual coordinates y the change is

    sum_i max((l_i - eta)y_i, (h_i + eta)y_i) + y . D_out t_out.

Testing each coordinate in both directions places -D_out t_out in
the enlarged basis intervals. Along eta tending to zero some basis
recurs infinitely often. Exterior choices converge to the selected
original endpoints and the basis values converge by linearity.
Closed inequalities preserve feasibility. Removing the perturbation
preserves every required nonzero sign. Thus the finite search succeeds
directly on the original intervals, even when K is a singleton.

For mass one on (1,4,9), take payoffs (0,6,10) and modes (0,2,0),
(0,0,1). Equal coefficients with unit bounds [-1,3] and [-2,2]
give a common parameter s in [-r,2r]. The middle payoff 6+2s
first ties the minimum at s = -3 and the maximum 10+s at s = 4.
The sharp radii are therefore 3 and 2. `verify_intervals` checks
both ties, an infinite radius and 3750 support problems against
independent enumeration in the nonnegative slacks t-l and h-t.

## Coupled measurement bands

Use `mode_radius(..., bands=[(a, lo, hi), ...])` to impose
r lo <= a.e <= r hi in addition to the coordinate bounds and balances.
The unit intervals must contain zero so the regions grow with r.
For each measurement introduce y = a.e with the stated bounds and
a zero payoff mode. Projection onto e is bijective at every radius,
including zero. Consequently all support values, ties and sharp radii
survive projection. Each new row has its own pivot in the y columns.
With n modes, q independent balances and k bands the basis search
has at most binomial(n+k, q+k) candidates.

For a direct certificate, stack coordinate rows, balance rows with
interval [0,0], and measurement rows into A. Write the oriented
response Bd = A^T c. Suppose a feasible unit vector t attains the
lower endpoint on every positive multiplier and the upper endpoint
on every negative multiplier. For any admissible e,

    (Bd).e - r c.(At) = sum_i c_i ((Ae)_i - r (At)_i) >= 0.

Equality holds at e = r t. Lean's `band_mode_iff` proves that the
perturbed gap is nonnegative for every e exactly when
f.d + r c.(At) >= 0. This is a per-direction theorem conditional
on the supplied certificate. To obtain such multipliers on paper,
write the lifted minimizing response as (Bd,0) = (E^T b + M^T g,-g)
+ (z,w), where E gives the original balances, M the measurements
and (z,w) the box residual. Then w = g, so (z,b,g) are precisely
the required multipliers. Balance rows automatically saturate.

For mass one on (1,4) with payoffs (0,5+x), take unit bounds
[-2,1] and [-1,3] on x and y. Impose -1 <= x+y <= 2 and
0 <= 2x-y <= 1 at unit radius. Adding the lower bounds gives
3x >= -1, attained at (-1/3,-2/3). Both measurement multipliers
are 1/3. The first tie occurs at radius 15 with error (-5,-10).
Without the bands the radius is 5/2. `verify_bands` intersects
boundary lines in the original plane and checks 200 cases across
both orientations, including redundant rows and collapsed regions.

## Worst loss beyond the first tie

Fix mass as well as any selected higher moments and let u be the
certified nominal optimizer. At radius r >= 0, regret is the greatest
improvement a feasible competitor can achieve over u when both face
the same perturbed payoff. Write sigma = 1 for maximization and -1
for minimization. For each feasible vertex v put

    d = v-u
    c_v = -sigma f.d
    s_v = max over unit errors t of sigma t.(Bd).

Both numbers are nonnegative by nominal optimality and admissibility
of zero. Then the entire regret curve is

    R(r) = max_v (r s_v - c_v).

Indeed fixed mass bounds every weight, so the feasible polytope is
compact. Each vertex has independent positive columns, since otherwise
a small signed kernel perturbation in either direction splits it into
two feasible points. Extend those columns to a basis after dropping
dependent moment rows. This proves completeness of basic_witnesses.
For fixed error the improvement of a mixture is the same mixture of
improvements, bounded by the displayed maximum. Conversely choose
a maximizing vertex and scale its support maximizer by r. This also
proves that the competitor is optimal for that particular error.

The first positive slope starts at min_{s_v>0} c_v/s_v, recovering
mode_radius, including zero for a vulnerable nominal tie and infinity
for an empty minimum. Later pieces need global competitors. For mass
one on (1,4,9), minimizing (0,1,7) with mode (0,2,5) gives

    R(r) = max(0, 2r-1, 5r-7).

The first tie occurs at 1/2, but at radius 2 the worst competitor
switches from node 4 to node 9.

regret_curve returns (start, slope, cost, unit_error, competitor)
for each piece. Keep the smallest cost at each slope and scan slopes
in increasing order. If the next line overtakes the last by its start,
discard the last line. It cannot win earlier against the preceding
envelope or later against the new line. Otherwise append at the exact
intersection. This retains one witness at multiple ties. The final
piece extends forever since its slope is largest. With rank k on p
nodes there are at most binomial(p,k) bases before deduplication.

Lean proves the finite segment comparison in regret_segment, the
final ray comparison in regret_tail and the
shared-error convex combination bound in regret_mixture. Vertex
enumeration, support attainment and the envelope algorithm are argued
above. Running python moment_envelope.py compares the returned pieces
with fresh optimizations at unit error polygon vertices for both
orientations, and checks their first positive slopes against mode_radius.

## Choosing the distribution before the error is known

For a prescribed radius r, allow the decision u to range over the whole
fixed-mass fiber. The nominal optimizer need no longer be best. With
the same sign convention as above, write

    g(u,e,v) = sigma (f + Bᵀe) · (v-u)
    V(r) = min_u max_(e,v) g(u,e,v).

Here e is an actual error in the scaled section and v is a feasible
rival. For example take unit mass, zero nominal payoff and independent
coordinate errors in [-r,r] on p nodes. Against node j the worst
regret is 2r(1-u_j). The uniform distribution therefore gives
2r(1-1/p), strictly improving every pure choice for r > 0 and p > 1.
Equal probabilities on the p attacks (each favoring its own node)
give this same expected regret against every decision.

### A finite certificate

A candidate center with worst loss at most z supplies an upper bound.
For the reverse inequality give probabilities q_i on admissible pairs
(e_i,v_i) such that every feasible vertex w satisfies

    sum_i q_i g(w,e_i,v_i) >= z.

By affinity this holds throughout the fiber. At least one attack then
achieves z or more against each decision. Lean's minimax_lower proves
the comparison with any uniform cap by exchanging the two finite sums.
Its hypotheses concern the finite table. The vertex reduction and
the search for probabilities are justified here.

### Generating attacks and bounding support

Start with any vertex. Against the current center maximize over rivals
by enumerating vertices and solving the earlier section support problem
for each displacement. Add one maximizing attack as a row to a game
whose columns are all decision vertices. Solve the restricted game and
take the barycenter of its optimal column probabilities as the new
center. Stop when the separation maximum is at most the restricted
value. This gives both sides of the certificate. Every violation adds
a new row since the center satisfies all previous caps. The section
solver chooses from finitely many basic errors (also when scaled to
zero), so termination follows even if restricted values repeat.

For completeness, minimize a free cap z subject to each game row
applied to the column probabilities being at most z, with probabilities
nonnegative and summing to one. At an optimal simplex basis with k
basic probabilities, exactly k row slacks are nonbasic, counting z as
a mandatory basic variable. Equivalently use the equality of total
mass and the k tight rows on those k columns. Subtracting the first
tight equation eliminates z and gives the nonsingular system in
equalizer. The transpose game on the same block gives the dual
probabilities by equalizing its columns. Finite LP duality and the
optimal basis theorem guarantee a basis feasible on both sides
(the free cap can also be shifted above a strict lower bound).
Zero basic probabilities are allowed. Testing all remaining rows and
columns certifies the solution directly.

In fact k <= n+1 for n original modes, independent of added band
variables. On the k selected columns, every difference of two tight
rows is a constant vector plus a linear combination of the n vectors
of mode evaluations on the decisions. The rival contributes only to
the constant and the nominal decision term cancels. Together with
the all-ones row these differences must have rank k. Thus the search
can stop at n+1, and both mixtures admit this support bound. The
decision bound counts mixed vertices, not individual grid nodes.

Run `python -B minimax_regret.py` for 108 rational checks against
explicit error corners and decision vertices, plus the three-node
uniform example. The solver enumerates bases and targets small grids.
This extension concerns the relaxed moment fiber only.

### Effective rank and a sharp diameter bound

For a restricted game A let d be the rank of the matrix with entries

    A_ij - A_i0 - A_0j + A_00.

The equalizer block of size k requires k-1 independent row differences
modulo constants. Restriction to selected columns cannot increase
this dimension, and changing the reference row preserves the span of
differences. Thus k <= d+1. In particular the solver can recompute d
on each restricted game, even before it has found all active attacks.
The centered entries pair error differences with differences of mode
evaluations, up to sign. Hence d is bounded by both the affine dimension
of the errors and that of the feasible mode evaluations. Constant modes
and directions eliminated by moment constraints disappear automatically.

Let q be the final dual mixture, with actual errors e_i and rivals v_i.
Write g(i,j) for the loss of decision v_i under attack j. Every rival
is feasible, so sum_j q_j g(i,j) >= z for the minimax value z. Also
g(i,i)=0. With sign s as in the solver and mode matrix B, put

    D = max_{i,j} [g(i,j)+g(j,i)]
      = max_{i,j} s (e_i-e_j) dot B(v_i-v_j).

The nominal payoff cancels. Average the dual inequalities with q and
exchange the two indices in a second copy. The diagonal has probability
sum q_i^2 and contributes zero. Consequently

    2z <= D (1 - sum q_i^2) <= D (k-1)/k <= D d/(d+1).

Here k counts positive attacks and d is the final restricted rank.
The middle step follows by expanding sum (q_i-1/k)^2 >= 0.
Lean's minimax_collision proves the first inequality for any finite
table satisfying the displayed hypotheses. The rank argument and
specialization to mode errors are mathematical arguments above.
For an a priori version take D over all admissible errors and rivals
and replace d by either affine dimension bound. The Python function
collision_bound uses only the returned dual and assumes its validity.

All factors are sharp. On the unit simplex with k >= 2 nodes, zero
nominal payoff, identity modes and box radius r > 0, each decision w
has worst loss 2r(1-min_i w_i). Indeed a rival at i can put the signed
payoff at +r there and -r elsewhere. The unique center is uniform.
Mixing these k attacks uniformly equalizes every decision, each pair
of distinct attacks gives 4r, and the centered rank is k-1 since the
loss matrix is 2r off the diagonal and zero on it. The minimax script
checks both signs through k=5 and checks the inequalities on all 108
earlier cases.

### Rigidity and stability of the diameter bound

On the positive support of q put u = 1/k, A_i = sum_j q_j g(i,j) - z
and B_ij = D - g(i,j) - g(j,i) for distinct indices. Then

    E = D(1-u) - 2z
      = D sum_i (q_i-u)^2
        + 2 sum_{i<j} q_i q_j B_ij
        + 2 sum_i q_i A_i.

Indeed the two loss terms in the middle sum combine to cancel the
expected loss in the last sum, since the diagonal vanishes. The
remaining pair weights sum to 1 - sum_i q_i^2 after doubling.
Lean proves the identity in minimax_deficit with the middle term
grouped by row. The lemma pair_slack_nonneg proves its rowwise sign.
The Python function diameter_deficit computes the three terms in
order for a certified dual, without rerunning the optimization.

All three terms are nonnegative. For D > 0 equality requires and
suffices that q be uniform, every distinct pair attain D, and every
rival have expected loss z. The latter means all rivals optimize the
same linear payoff at the mean error, by linearity and dual feasibility.
If D = 0 the identity forces z = 0 for nonnegative regret but imposes
no uniformity. For the rank bound add D(1/k - 1/(d+1)) to E, so
positive-diameter equality also requires k = d+1.

For E < D/k^2 set h = 1/k - sqrt(E/D). Each probability is at least
h > 0 by the first term. Hence every B_ij is at most E/(2h^2)
and every A_i is at most E/(2h). Thus near equality controls even
the worst pair and the worst rival on the support. These consequences
follow on paper from the formal identity and the sign hypotheses.

## Exact minimax solution for independent payoff intervals

With only unit mass prescribed, take independent signed rewards in
[a_i,b_i] and maximize. For minimization negate and reverse each
interval. A fixed positive mass scales the resulting decision and
value by that mass. Write w_i = b_i-a_i. Against decision x and
pure rival i the coefficient of reward i is 1-x_i >= 0 and every
other coefficient is nonpositive. Hence attack i sets reward i to
b_i and all others to their lower endpoints. Pure rivals suffice by
linearity. The primal and dual bounds for probability vectors x,q are

    upper = t - a.x,      t >= b_i - w_i x_i
    lower = b.q - c,      c >= a_i + w_i q_i.

Indeed the expected reward vector under q is a + w q coordinatewise.
Lean's interval_regret_gap proves

    upper - lower = sum q_i (t-b_i+w_i x_i) + sum x_i (c-a_i-w_i q_i).

Thus zero products certify optimality. interval_regret_optimal proves
the comparison to every feasible alternative given these products,
normalization and dual feasibility. Feasibility of the proposed center
and the construction below are proved here. For a fixed optimal dual,
the identity also characterizes *all* optimal centers by the same zero
products, since each summand is nonnegative.

### Two stopping rules

Put A = max a_i and choose h attaining it. Necessarily t >= A since
x_i <= 1. Ignore b_i <= A during the scan. All remaining widths are
positive. Sweep t down through remaining b_i in descending order,
ending at A. For the processed prefix P maintain

    M = sum_P (b_i-t)/w_i,   C = sum_P (A-a_i)/w_i,   R = sum_P 1/w_i.

Start empty. On entering i at t=b_i, first check whether adding it
would bring C to at least one. If so, stop with c=A, set q_j to
(A-a_j)/w_j on P and assign q_i = 1-C. This fits the dual cap,
and i is tight with zero decision weight. Otherwise include i and
update C,R. The mass M grows at rate R per unit descent. If it would
reach one by the next event, descend exactly (1-M)/R and stop.
Set c=A+(1-C)/R and q_j=(c-a_j)/w_j on P, now summing to one.
All unassigned probabilities are zero. Equal upper endpoints can be
processed in any order since the intervening descent is zero.

If neither rule fires, at the floor use c=A and the prefix probabilities
from the first rule, placing the unused probability at h. In this case
w_h=0 since a positive width would already require mass one at h.

In every case use x_j=(b_j-t)/w_j on P and zero elsewhere, then add
any leftover mass to h. This preserves the primal inequalities.
Whenever mass remains, c=A and h is dual tight because its probability
is zero or its width vanishes. Processed nodes are tight on both sides.
This proves complementarity including at ties. Sorting costs O(p log p)
comparisons and the scan takes O(p) rational operations.

For example with intervals [0,6], [0,5], [4,4], the capacity rule
stops at t=5. The center (1/6,0,5/6) and attacks (2/3,1/3,0)
certify value 5/3. The deterministic coordinate absorbs spare mass
even though it never appears as an attack.

Run `python -B minimax_regret.py` for all 9330 ordered lists of one to
five intervals with endpoints in {-1,0,1}. Through length three the
test also solves the full corner game independently by basis search.

### The entire optimal face from a scalar profile

For t >= A define m_i(t) = (b_i-t)/w_i if b_i > t and zero
otherwise. This avoids dividing by zero even for deterministic rewards.
The cap inequalities and nonnegativity say exactly x >= m(t).
Thus t is feasible iff M(t) = sum m_i(t) <= 1. For every unit decision,

    t - a.x = P(t) + sum_i (A-a_i)(x_i-m_i(t)),
    P(t) = t - A + sum_i (A-a_i)m_i(t).

Lean proves the identity in interval_profile and the vanishing
criterion under feasibility in interval_profile_eq. Consequently
P(t) is the least capped objective at t. Its minimizing slice is
m(t) plus mass 1-M(t) distributed arbitrarily on J = {i : a_i = A}.
At a globally minimizing threshold every such decision has actual
threshold exactly t, since any slack would permit a strict decrease.

The feasible thresholds form a closed ray. On it P is convex and
piecewise linear, increasing strictly beyond max b_i. Scan downwards
as before, stopping at A or the first point M=1. Between events a
unit descent increases M by sum 1/w_i and the mandatory cost by
sum (A-a_i)/w_i over the current active set. The smallest and largest
sampled minimizers delimit the full optimal interval [L,U].

For each i in J trace x^i(t) = m(t) + (1-M(t)) e_i. Between sampled
thresholds these curves are affine. Their sampled points therefore
generate the whole optimal face by convex combinations. To identify
its vertices, note that t = value + a.x is affine on that face.
At L and U every slice vertex is consequently extreme. At an interior
sample t all indices j with b_j=t belong to J, since otherwise P
would have a positive slope jump. If any such j differs from i,
then x^i_j(t)=0. A decomposition using a smaller threshold would
force positive mass there, so by affinity all terms must have the
same threshold. Slice extremality now suffices. If only i bends,
its bend cancels in x^i, giving a strict interpolation of neighboring
samples with distinct thresholds. This proves the exact filter in
interval_centers. Coincident choices at M=1 are emitted once.

For [0,4] twice and [2,2] twice the optimal interval is [2,4].
The centers form a triangle with vertices (1/2,1/2,0,0) and the last
two unit vectors. For [0,6] twice, [3,4] and [3,3], the value is 3
on [15/4,6]. At t=4 the extra vertex (1/3,1/3,0,1/3) illustrates
why keeping only the two endpoint slices would fail.

Run python -B minimax_regret.py for both examples and the 9330 cases
above. Through length three and for the extra-vertex example the test
independently intersects the unit mass equation with every choice of
p-1 active corner caps or zero coordinates, rejecting singular and
infeasible intersections, and compares the full vertex sets.

### The optimal rival mixtures and uniqueness of the center

Here an attack index names a rival i with payoff difference
b_i - w_i x_i - a.x, where w_i = b_i - a_i. We describe mixtures
over these indices, keeping duplicate rivals distinct. This does
not enumerate distributions over all corners of the uncertainty box.

Fix any optimal x,t from interval_simplex. For a probability vector
q impose a_i + w_i q_i <= c. The dual objective is b.q - c.
By interval_saddle_iff, equality with the primal value holds exactly
when both conditions below hold.

* q_i vanishes unless b_i - w_i x_i = t.
* Wherever x_i > 0 we have a_i + w_i q_i = c.

Indeed each term in the two slack sums is nonnegative, so a zero
gap forces every product to vanish. On this face c = b.q - value,
hence projection to q preserves vertices. Also c >= A = max a_i.

For a tight rival with positive x_i and positive width, force
q_i = (c-a_i)/w_i. A positive x_i with zero width or a slack rival
constraint forces c = a_i = A. The remaining tight indices are free.
Each free index has lower bound zero and, for positive width, upper
bound (c-a_i)/w_i. A zero width supplies no upper bound.

To enumerate vertices choose any subset of the bounded free indices
to fill to capacity. Combine them with the forced indices into S.
Start at c=A and compute spare mass after filling S.

* At the floor at most one free index can be strictly between its
  bounds, since two would allow a small transfer in either direction.
  Assign all spare mass to any one permissible remaining free index.
* Above the floor even one such index allows a two-sided perturbation
  of c, absorbing the mass change from S in that index. All free
  indices must therefore be at bounds. The mass equation fixes
  c-A = spare / sum_{i in S} (1/w_i). S cannot be empty here.

Conversely these active bounds and normalization determine each
emitted point uniquely, proving extremality. interval_attacks removes
duplicates at zero capacities. The subset search can be exponential.
For [0,6] twice and [1,3] twice, the four choices of filled free
indices give thresholds 3, 2, 2 and 3/2. All four mixtures are extreme.

If any optimal c exceeds A, every positive coordinate of an optimal
x has positive width and positive attack probability. Its cap is
therefore tight. Any other optimal y with threshold no larger must
satisfy y_i >= x_i on this support, hence everywhere. Unit mass
forces equality. Ordering the two thresholds proves uniqueness
(interval_center_unique), even when the attack face has many vertices.

Run python -B minimax_regret.py. In addition to checking the dual
objective in the 9330 cases, the test intersects active constraints
of the negated transposed rival game through length three and for
all 715 unordered lists of four intervals on {0,1,2,3}. The latter
also check uniqueness whenever the largest optimal c exceeds A.


## Projecting the optimal attack face without enumerating vertices

Fix an optimal center and let F be the forced indices above, T all
tight rivals. For a nonempty positive-width set S write

    C(S) = A + (1 - sum_S (A-a_i)/w_i) / sum_S (1/w_i).

This is where the strictly increasing sum of capacities reaches one.
The largest optimal threshold is C(F), unless a support coordinate
fixes c=A. In the unrestricted case F contains the entire nonempty
center support. The smallest threshold is max(A,C(T)), or A if T
contains a zero-width rival that can absorb arbitrary spare mass.
Existence of the original saddle guarantees the bounds are consistent.

Indeed the forced mass must be at most one and the total capacity
at least one. These conditions suffice throughout the closed interval.
Assign forced masses first, then fill free coordinates in order up
to their capacities or the remaining mass. After each step the
unused capacities still cover the remainder. This gives a witness
even at an interior threshold that no vertex realizes.

Lean proves the finite box criterion (box_mass_iff), the positive
width rule (tight_attack_box), and its connection to the saddle
identity given finite local boxes (attack_threshold_iff). The
unbounded zero-width case and affine inversion above are handled
in Python. interval_attack_slice uses linear work after the sorted
center solve, counting rational operations. For two [0,6] and k
copies of [1,3], k positive, the range is [1+4/(3k+2),3].
There are 2^k distinct vertices since every free subset gives
positive filled capacities and a distinct support.

## Optimizing a secondary score over all optimal attacks

Given signed scores s, best_attack maximizes s.q. Negating s also
gives the minimum. For instance an indicator measures how much attack
probability a specified group can receive without sacrificing optimality.

At fixed c, fill forced capacities first and then free capacities in
descending score order. Moving mass from a later free coordinate to
an earlier unsaturated one preserves feasibility and weakly improves
the score. A zero-width free coordinate absorbs all remaining mass.

If c is fixed at A this finishes the solve. Otherwise start with the
nonempty forced set and append free coordinates in score order. For
each prefix including the forced set, track its mass and score as
affine functions of c-A, adding intercept (A-a_i)/w_i and slope
1/w_i for mass and multiplying both by s_i for score. Evaluate the
score where the mass reaches one. Stop before a zero width or when
the intercept exceeds one. All later finite crossings lie below A.

These crossings and the feasible floor suffice. Each crossing gives
a feasible full prefix. Between crossings the identity of the last
partially filled coordinate stays fixed, so its mass and the total
score are affine. The upper threshold is the forced crossing and the
lower one is the full crossing or the floor. This proves completeness
even with tied scores. Sorting takes O(p log p) comparisons and the
scan and final reconstruction take O(p) rational operations.

Lean proves a supporting inequality for this argument. Subtract a
common price from every score. For the marginal coordinate's price
its reduced score vanishes, and unused lower scores contribute
nonpositively to any change. For filled coordinates filled_score
bounds the change by reduced score times (c'-c)/w_i, allowing
negative reduced scores on forced coordinates. attack_score_bound
sums these inequalities and cancels the price. In particular a zero
total slope certifies global optimality. The scan proof is on paper.

Run python -B minimax_regret.py for signed comparisons in both
directions against the enumerated vertices. With two [0,6] and
100 copies of [1,3], score the first two zero and the next two
groups of fifty +1 and -1. The maximizing threshold is 39/38
and the score is 25/38, checked without listing the 2^100 vertices.

## A price test for the entire maximizing face

Given any feasible (c,q), let L be the largest score among free
coordinates with spare capacity (including all unbounded ones).
Let U be the smallest score among free coordinates carrying mass.
Use minus and plus infinity for missing bounds. A transfer at fixed
c proves L <= U is necessary. For any price p in this interval,
free scores above p are filled and those below p are empty. Define

    D(p) = sum_forced (s_i-p)/w_i
         + sum_free_positive_width max(0,s_i-p)/w_i.

Subtract p times the mass balance. Every competitor at c' has score
gain at most D(p)(c'-c), by attack_price_optimal in Lean. Forced
coordinates move exactly with their caps, tied scores disappear,
and empty lower scores cannot help. Thus require D(p)=0 above the
floor, D(p)<=0 at the floor, and no sign test if c is fixed.

These conditions are also necessary. When c is movable, the forced
set is nonempty, so D decreases strictly from positive to negative.
If U is finite, increase c slightly, growing forced caps and all
free caps scoring above U. Pay for this by shrinking one positive
free coordinate scoring U. The gain per unit increase is D(U),
so D(U)<=0. Above the floor, if L is finite, decrease c slightly,
shrinking forced caps and all free caps scoring above L. Also
shrink any filled bounded ties at L and place the released mass
on a slack tie at L. All shrinking caps are positive above the
floor and strictly slack caps stay slack for sufficiently small
steps. The gain per unit decrease is -D(L), hence D(L)>=0.
Missing endpoints impose no corresponding inequality.

Consequently the root works above the floor. At the floor raise it
to at least L. To compute the root, start with the forced mean
weighted by reciprocal widths. Append descending free scores while
they exceed the mean. Each update keeps the mean below the latest
appended score, so at termination exactly the positive terms enter
the root equation. An unbounded coordinate permits early termination
since L already dominates its score and every remaining score.
Using the minimum input score for a missing lower bound is harmless.

Python attack_price checks feasibility and this price independently
of best_attack, in O(p log p) rational operations for p intervals.
The large example has price 75/76. The small regression checks both
acceptance and rejection across enumerated vertices, including ties.
The necessity and root construction arguments here remain informal.

## Projecting the exposed face from one certificate

Fix a single maximizing attack (c,q) and its certified price p.
For a feasible competitor (c+d,v), the score loss is exactly

    -D(p)d + sum_i [slope_i d - (s_i-p)(v_i-q_i)].

Every term is nonnegative. Lean's attack_tie_iff proves that the
loss vanishes exactly when each term vanishes, assuming equal mass,
the slope sign and the local inequalities. reduced_score_tight_iff
factors the local equality for a coordinate of rate r into
s_i = p or v_i = q_i + r d. This includes r = 0 for unused slots.

Thus a single price describes all maximizers. Keep the forced caps,
promote free scores strictly above p to forced caps, discard scores
strictly below p and leave only ties free. Unbounded slots cannot
be promoted by the price lower bound. A negative D pins the level
to the floor, and an originally fixed level stays fixed. Otherwise
the same mass projection as for the original face applies. These
conditions suffice because they make every loss term zero.

Python maximizing_attack_slice implements this reduction in O(n log n)
rational operations including price discovery. It returns the score,
closed level interval and a witness at the requested level (default
left endpoint). The endpoint comparison uses the fact that the level
equals b.q minus the game value and is therefore affine on the face.

For two [0,6] and three [1,3] with scores (0,0,1,3/5,-1), the price
is 3/5. The first three caps must bind and the last slot stays empty.
The fourth mass (9-5c)/6 lies between zero and (c-1)/2 precisely for
3/2 <= c <= 9/5. The score stays 2/5 throughout. Both 7/5 and 2
are feasible levels before scoring and excluded afterwards.

## Dimension and relative interior of maximizing attacks

After the price reduction, take the midpoint c of the maximizing level
interval [L,H]. Fill all forced caps and let R be the remaining mass.
For each tied slot use capacity u_i = (c-a_i)/(b_i-a_i) for positive
width and 1 for zero width. The latter bound follows from unit mass.
Write U = sum u_i and k = number of positive capacities. Assign each
tie R u_i/U if U > 0 and zero otherwise. Then the affine dimension is

    [L < H] + (k-1 if 0 < R < U else 0).

In particular this tests uniqueness even when the threshold is fixed.
To prove it, first consider the midpoint slice. At R = 0 or R = U all
ties are determined. Otherwise the proposed assignment is strictly
between both bounds on each positive slot. Transfers between each
such slot and a common reference slot span k-1 independent directions.

Now vary the level. Each capacity, R and U-R is affine and nonnegative
throughout the interval. Any of them vanishing at its midpoint vanishes
identically, including for a singleton interval. Thus every inequality
tight at the proposed assignment holds with equality on the whole face.
This proves relative interior since the finitely many remaining strict
inequalities persist in a neighborhood within the affine hull. It also
shows that the level kernel in the direction space is exactly the space
of midpoint slice directions. Projection onto the level adds one
dimension precisely when L < H. Dropping the level preserves dimension
because c = b.q minus the game value.

Lean's slack_extension_iff formalizes the finite inequality criterion
over ordered fields. For slacks s here and v at any other maximizer,
one can move past this point away from the other by a common positive
step e exactly when every zero of s is a zero of v. The proof shortens
the step to s_i/(v_i-s_i) whenever the next constraint would fail.
The dimension calculation above remains a paper proof.

Python attack_geometry takes linear work after the price reduction.
For two [0,6] and three [1,3] with all scores zero, the level ranges
from 15/11 to 3. There are three positive ties at the midpoint and
the dimension is three. The earlier nonconstant scores reduce it to
one. Run python minimax_regret.py to compare with exact ranks of
maximizing vertex differences and check tight inequalities against
all maximizing vertices.

## Exact group mass on an exposed attack face

For any subset G, attack_group_range returns both extrema of q(G)
among score maximizers, each with a level and a full rational witness.
It needs two linear passes after face reduction, up to constant factors.
Convex combinations of the two witnesses realize the entire interval.

At level c write f,g for forced mass inside and outside G and r,s
for the corresponding sums of tied capacities (unit cap at zero
width). Then y = q(G) is feasible exactly when

    max(f, 1-g-s) <= y <= min(f+r, 1-g).

Indeed the two tied pools must absorb y-f and 1-g-y. Each pool can
absorb any amount between zero and its total capacity by filling in
order until the requested amount is exhausted. Prioritizing ties in G
therefore attains the upper bound. Prioritizing the complement gives
the minimum at that level.

The first upper ceiling increases weakly and the second decreases
weakly. Their difference f+g+r-1 has slope equal to the sum of
reciprocal widths over forced slots and preferred positive-width ties.
Clamp its zero to the feasible level interval. With a preferred
zero-width tie the difference is already nonnegative at the left
endpoint. With zero slope both ceilings are constant. In either case
use the left endpoint. Apply the same maximum rule to the complement
to minimize y, allowing a different level.

For two [0,6] and three [1,3] with zero scores, take G to be one
[1,3] slot. Its ceilings are (c-1)/2 and 1-c/3. At the endpoint
levels 15/11 and 3 the maxima are 2/11 and zero, yet at 9/5 the
slot can carry 2/5.

Lean group_split and group_fill prove the aggregate feasibility and
attainment steps. group_peak proves the endpoint or crossing rule
with t measured from the left endpoint. The reduction from individual
slots to pools remains on paper. The independent cases in
minimax_regret.py check every subset against maximizing vertices
and certify both returned attacks with attack_price.

## Simultaneous quotas and elimination of the attack level

Partition the slots into groups and prescribe nonnegative masses y_g
summing to one. On the maximizing face write t = c - max(a), with
original range [L,H] in this shifted coordinate. For group g let

    f_g + r_g t = sum of forced caps
    h_g + s_g t = sum of forced and tied caps.

Use unit capacity for a zero-width tie. Both rates are nonnegative.
At fixed t the necessary and sufficient condition is

    f_g + r_g t <= y_g <= h_g + s_g t    for every g.

Necessity follows by summation. For sufficiency assign the forced
caps, then fill ties independently within each group until its quota
is met. The total mass is already one. Lean pool_totals_iff glues
two disjoint lists of individual boxes with prescribed totals using
box_mass_iff. Lean
partition_totals_iff proves the finite partition statement by induction.
Nodup of the concatenated lists gives disjointness at each splice.
Empty groups automatically require quota zero.

Zero rates give direct tests. For positive rates the exact level
interval is obtained by raising L to each (y_g-h_g)/s_g and lowering
H to each (y_g-f_g)/r_g, using maxima and minima respectively.
Equivalently compare each lower cut with each upper cut, including
the original endpoints, as proved in Lean common_level_iff. In
particular the cross-group inequalities in quota space are

    r_j (y_i-h_i) <= s_i (y_j-f_j)    when s_i,r_j > 0.

These and the endpoint and zero-rate tests give a half-space
description with no level variable. attack_partition_slice instead
intersects the cuts in linear time after face reduction and returns
the unshifted level interval and a witness at any requested level.

For two [0,6] followed by three [1,3] and zero scores, group the
slots consecutively in sizes 2,1,2. The quotas (1/2,2/5,1/10)
pass all three separate group range tests. Yet the first group
forces c/3 = 1/2 and the second needs (c-1)/2 >= 2/5. Thus no
common level exists. With scores (0,0,1,3/5,-1) the quotas
(5/9,1/3,1/9) instead select exactly c = 5/3.

Run python minimax_regret.py for these examples and an independent
check of two-group sections. Project all attack vertices to group
mass and level. Every edge of this convex hull joins projected
vertices, so intersecting all vertex pairs with a fixed mass line
recovers both extremal levels, including degenerate sections.

## Moving quotas on a maximizing face

For probability vectors x and y, attack_quota_segment finds every
u in [0,1] for which x + u(y-x) is attainable. Substitute this
vector into the level cuts above. Each upper cut minus each lower
cut, and each zero-rate slack, must satisfy A + B u >= 0. Positive
B raises the left endpoint to at least -A/B. Negative B lowers the
right endpoint to at most -A/B. A negative constant slack rules
out the entire segment.

Sufficiency follows pointwise from common_level_iff and
partition_totals_iff once the box sums are identified with the
affine caps. The envelope sweep below reduces the quadratic pair
scan to O(g log g) rational operations and O(g) extra space for
g groups after aggregation. Neither original
endpoint needs to be attainable. For a nonempty result, obtain
witnesses from attack_partition_slice at the surviving endpoints.
Interpolating both levels and allocations gives witnesses throughout
because the bounds are affine and the objective stays optimal.

In the five-slot zero-score example, move from (1/2,0,1/2) to
(1/2,1/2,0). The first quota fixes c = 3/2. The second group can
take at most 1/4 and the third at most 1/2. Exactly [0,1/2]
survives, or [1/2,1] in reverse. The two-group tests independently
recover the mass extrema by scanning the maximizing vertices.

### A linear certificate for the entire quota path

Write L_i and U_j for the affine lower and upper level cuts, including
the two constant endpoints. Build the maximum envelopes of L and -U.
For each slope keep only the largest intercept. Insert lines by
increasing slope, recording when each becomes maximal. If a new line
crosses the last line at or before the latter's activation, pop the
last line and retry. Before activation its predecessor dominates it,
and from activation onward the new line dominates it
(`line_crossing_iff`, `discard_middle_iff`). Otherwise the new line
lies below the last line before the crossing and above the entire
old envelope afterwards. This preserves the envelope by induction.
Each line enters and leaves the stack at most once.

Merge both stacks in activation order. Emit U_j - L_i initially and
after each change of active pair. With p and q input lines this gives
at most p+q-1 slacks. At every parameter one emitted slack equals
min U - max L, and every emitted slack bounds this difference from
above everywhere. Thus their pointwise minimum is exact, even outside
[0,1]. Simultaneous events may emit a redundant pair. The Lean lemma
`swept_level_iff` proves feasibility given this coverage condition.
`affine_cell_iff` also allows checking dominance on each bounded
cell at just its two endpoints. The Python implementation clips
against each emitted slack globally, keeping zero-rate tests separate.

The regression compares against all nine pair differences for each
of 7,056 pairs of three-line families with coefficients in {-1,0,1}.
It checks both the clipped interval and the minimum slack at 0, 1/2
and 1, including cases where no parameter works.

### Exact obstruction size for an empty quota path

Let m(t) be the least of the emitted slacks, including the zero-rate
tests. The sweep preserves m pointwise. Consequently
`attack_quota_margin` computes the largest common additive tightening
v = max m(t) on [0,1]. When v < 0, adding -v to every slack is the
smallest uniform relaxation that restores feasibility. This depends
on the normalization above, since level gaps and zero-rate mass
slacks can have different units.

Negate the cuts and reuse the maximum hull. Active slopes of m now
decrease. At 0 take the smallest slope among tight cuts and at 1 the
largest. If either points downhill into the interval, or is flat,
that cut alone certifies the endpoint maximum. Otherwise the active
slope changes from positive to nonpositive in the interior. A flat
cut again suffices. For a strict change, write the two tight cuts
as a+bt and c+dt with b > 0 > d. Every common lower bound w at any
parameter satisfies

    (b-d)w <= bc-da.

Indeed multiply the first inequality by -d and the second by b and
add. Equality holds at the crossing. Lean proves this elimination in
`opposing_cuts` and the directional optimality test in `margin_optimal`.
The Python solver subtracts v from all cuts and clips once more to
return the entire maximizing interval. Total cost stays O(g log g).

In the five-slot example take quotas (2/5, t/2, 3/5-t/2).
The first group forces level 6/5. The third and second groups then
give slacks -2/5+t/2 and 1/5-t respectively. They require t >= 4/5
and t <= 1/5. At t = 2/5 both equal -1/5 and every other slack is
at least that large. Thus the pair certifies the exact deficit.
The global lower level 15/11 already gives a constant obstruction
of 6/5 - 15/11 = -9/55, which underestimates the required relaxation.
The regression also checks all 381 nonempty subsets of up to five
of the nine small lines against exhaustive crossing enumeration.

### Optimal margin over a sliding quota window

Suppose the parameter may vary over a chosen closed interval of length
h in [0,1]. The attack may be chosen after observing the parameter.
Write V(h) for the largest margin guaranteed throughout such a window.
Then V(0) is the peak margin above. The largest h with V(h) >= 0,
when one exists, is exactly the length of the feasible quota segment.

To compute the entire curve, exchange the roles of height and parameter.
At height v a cut a+bt >= v gives a lower bound (v-a)/b for b > 0
or an upper bound (v-a)/b for b < 0. Include 0 among lower bounds
and 1 among upper bounds. Retain every flat cut as v <= a.
Writing L for the largest lower bound and U for the smallest upper
bound, the possible window starts are precisely [L(v), U(v)-h].
In particular any one maximizing window can be recovered by taking
its left endpoint to be L(V(h)).

Sweep these two envelopes in v using the same active-pair algorithm.
By Lean's `swept_window_iff` it suffices to impose h <= A-rv for
each emitted difference A-rv. Each r is nonnegative. The only zero
rate comes from the two domain boundaries and gives h <= 1.
For positive r use `width_inverse_iff` to obtain v <= (A-h)/r.
Taking the minimum of these lines and the flat ceilings gives V.
Thus V is concave, continuous and nonincreasing. With N input cuts
there are at most N+1 ceilings after the sweep, counting flat cuts,
so the complete curve requires O(N log N) arithmetic and O(N) space.
The Lean results assume the bound representation and sweep coverage.
The construction of the hulls is checked computationally.

`attack_quota_frontier` returns exact rational knots for linear
interpolation. For the preceding five-slot path they are

    (0, -1/5), (3/5, -2/5), (1, -4/5).

Indeed at start x the two opposing cuts give -2/5+x/2 and 1/5-x-h.
Balancing gives x = 2/5-2h/3 until h = 3/5, then x = 0 is optimal.
The computed envelope confirms that all other cuts allow these values.

The regression in `python -B minimax_regret.py` covers the 381 families
above and quota paths. Independently set x = (1-h)y for 0 <= y <= 1.
The worst value of each cut is a + min(0,b)h + b(1-h)y. The original
peak solver on these lines checks both ends and the midpoint of every
reported piece. This suffices because a concave function agreeing with
its chord at an interior point coincides with it on the whole interval.
The test also identifies the initial plateau length with the length of
the original maximizing span.

## Nested optimal windows with segment certificates

`attack_quota_windows` returns triples (h,V(h),x) and one proof per
adjacent pair. Interpolate both value and start. The resulting optimal
windows [x,x+h] grow by inclusion, so increasing the required width
never discards a previously covered parameter.

At each knot take x = L(V(h)). This decreases weakly as h grows.
While V stays at its peak, x is constant. Below the peak we have
U(V(h))-L(V(h)) = h. Indeed all flat ceilings are at least the peak,
so strict slack would let us raise the height by continuity. Thus the
right endpoint increases weakly below the peak. At the last peak
width it already equals U(peak), since that width is the entire
maximizing span. Linear interpolation preserves both endpoint orders.

Write a row as (a,b,c,k), meaning k v <= a + b x + c h. A cut gives
c = min(0,b), k = 1 by testing its worse endpoint. Add the walls
(0,1,0,0) and (1,-1,-1,0). Feasible triples form a convex set.
Hence joining the two knot witnesses attains their chord, which is
the computed frontier on this piece.

Why must a short proof exist? At the midpoint of that chord every
tight row is tight at both ends, since its slack is affine and
nonnegative. A tight flat cut alone proves optimality. Otherwise
the tight rows must have both signs of b. With only one sign we
could move x slightly to make all rows strict, then increase v.
Finiteness preserves the other strict inequalities. The two walls
cannot both bind at an interior width. Thus any opposing pair i,j
with b_i > 0 > b_j has positive combined height coefficient K when
weighted by -b_j and b_i. Its start coefficient vanishes.

Lean's `window_pair_bound` gives the resulting inequality K v <= A+C h.
`window_segment_optimal` proves that endpoint feasibility and equality
in such a bound certify the entire chord against arbitrary starts.
These lemmas verify the certificate argument independently of hull
construction. The Python regression checks row membership, weights,
endpoint feasibility, tightness and nesting. On the five-slot path
the first proof uses the opposing cuts and the second replaces the
rising cut by the left wall.

## Recovering all optimal starts in the frontier sweep

Keep the two source rows of each inverse-envelope cell. If the
lower line is a+bv and the upper line c+dv, then b >= 0 >= d.
For b > d their width constraint gives the global ceiling

    v <= (c-a-h)/(b-d).

The remaining case consists of the two walls and gives h <= 1.
Every pair is valid globally, including pairs encountered only at a
simultaneous event. The sweep includes an extremizing pair at each
height, so the minimum of these ceilings and the original flat cuts
is exact. Equal ceilings may keep any one proof.

On a descending segment the lower and upper start bounds coincide
for the selected pair. Thus x = a+bv throughout. At a shared knot
both proofs give the same x by feasibility. The only possible flat
segment is a prefix. Let [L,U] be the maximizing span of the original
cuts and H = U-L. For h <= H the optimal starts are exactly [L,U-h].
At H the first descending segment recovers L, or L = 0 if H = 1.
This gives both endpoints by linear interpolation, even for H = 0.

A competitor of height w at the same width on a descending piece
has start y satisfying

    x - b(v-w) <= y <= x - d(v-w).

Evaluate the two inverse lines at w. A wall makes the corresponding
displacement bound zero. Lean proves the undivided bounds and
uniqueness in window_localization, and the plateau characterization
in window_starts_iff.

For N cuts the hulls and merged cells have linear size. Sorting costs
O(N log(N+1)) comparisons. With expected constant-time dictionary
operations the remaining work is linear, including proof recovery
and all start ranges. Space is O(N), ignoring rational bit lengths.
Run python minimax_regret.py to check the solver underlying
attack_quota_start_ranges against direct start bounds at knots and
midpoints, including 129 small systems with duplicated rows.

## One anchor for every window width

Suppose the window must expand from a point t at constant left and
right speeds t and 1-t. At width h its endpoints are (1-h)t and
(1-h)t+h. This describes every affine start policy feasible through
width one, since the start must then be zero. The allocation may
still adapt to the realized parameter.

How much margin does this restriction cost relative to V(h)?
For a cut a+bu the worse endpoint gives signed excess

    a + min(0,b)h - V(h) + b(1-h)t.

For fixed t this is affine on each frontier piece. Its minimum over
all widths is attained at a knot, even if the worst cut changes
inside a piece. Thus maximize the minimum of these lines in t over
the unit interval and negate the result. Width one gives zero loss
for every anchor, so the worst loss is always nonnegative.

Lean's anchor_knots_iff proves the reduction assuming an interpolating
knot cover. anchor_optimal combines it with margin_optimal. One tight
line pointing downhill into the domain at an endpoint, a flat tight
line, or two opposing tight lines suffice to bound every competitor.
The opposing lines can come from different widths.

For the five-slot path above, width zero gives loss at least
1/5-t/2 from the rising cut. Width 3/5 gives at least 2t/5 from
the falling cut. They meet at t = 2/9 with loss 4/45. Checking
all cuts at widths 0, 3/5 and 1 shows this bound is attained.
The strict opposing slopes imply uniqueness.

attack_quota_anchor returns the exact loss, all optimal anchors as a
closed interval, and the binding rows with their widths. For N cuts
and K knots the reduction uses O(NK) space and O(NK log(NK+1))
rational operations. Run python -B minimax_regret.py for comparison
against all intersections of both endpoint losses on the small
families, including flat and duplicate cuts.

## Sharp tracking error for nested windows

Write r = 1-h and let x be the adaptive start. The two endpoints of
the anchored window both move by rt-x. Minimize the maximum absolute
displacement E over t in [0,1]. Linear interpolation makes the knots
sufficient. At r > 0 the allowed anchors form [(x-E)/r,(x+E)/r].
At r = 0 the start is zero and imposes no restriction.

Every interval meets [0,1] since 0 ≤ x ≤ r. Comparing each lower
endpoint with each upper endpoint therefore gives the exact formula

    E = max |s x - r y| / (r+s)

over pairs (r,x), (s,y) with positive unused lengths, allowing repeats.
For r ≥ s nesting says 0 ≤ x-y ≤ r-s. Hence

    s x - r y = s(x-y) - (r-s)y ≤ s(r-s),
    r y - s x = (r-s)y - s(x-y) ≤ s(r-s).

With q = s/r this bounds the ratio by r q(1-q)/(1+q). Its maximum
is C = 3-2√2, since C(1+q)-q(1-q) = (q-(√2-1))².
The nested path x = min(r,q) attains the ratio q(1-q)/(1+q)
at r = 1 and s = q. Thus the constant is sharp for nested paths.
The rational tests iterate q ↦ 1/(2+q) toward the maximizing q.

Lean's tracking_pair uses the sufficient condition (1-C)² ≤ 4C
so rational upper certificates also work. tracking_exists takes
clipped lower endpoints l = max(0,(x-C)/r), with l = 0 at r = 0.
It constructs a common anchor by keeping the largest lower endpoint.
tracking_pivot proves that a newly selected endpoint respects every
upper bound. tracking_margin transfers displacement to loss at most
L E for cuts of absolute slope at most L, absorbing the width term
into the intercept. This does not establish sharpness for margin loss.

attack_quota_tracking solves the signed displacement problem with two
lines per knot, using O(K log(K+1)) rational operations and O(K) space
after the window sweep. It returns E, the full optimal anchor interval
for tracking, and L E. Use attack_quota_anchor for exact margin loss.
The tests compare both solvers and check the pair formula independently.

## Sharp margin loss for affine cuts

For any finite nonempty family of affine cuts with absolute slopes at
most L, the optimal constant anchor loses at most

    L g^5 = L (5 sqrt(5)-11)/2,    g = (sqrt(5)-1)/2.

This improves the displacement estimate for margin loss. It is sharp
over affine families. Realizability of the extremal cuts by the
original quota data is a separate question.

Write V(r) here for the adaptive height at width 1-r. At a proposed
loss D >= 0 every rising cut gives a lower bound on t and every
falling cut an upper bound. Each individually meets [0,1] by adaptive
feasibility. Flat cuts and r=0 impose no restriction. Thus it suffices
to compare each rising bound with each falling bound at the frontier
knots, since the signed excess interpolates between knots.

Reflect the domain if necessary so the rising bound has the smaller
unused length s <= r. Divide heights and slopes by the rising slope
A > 0. Write the two normalized cuts at unused length r and start x
as a+x and c+b(r-x), with b > 0. Put u=V(s)/A and v=V(r)/A.
The two anchor constraints are compatible exactly when

    D/A >= [br(u-a) + s(v-c-br)] / (br+s).

The crucial extra information is that both cuts constrain both
adaptive heights. At the shorter unused length let y be an optimal
start. Then u <= a+y and u <= c+b(s-y), with y <= s. At the longer
length eliminate x to get (1+b)v <= ba+c+br. Consequently

    (1+b)[br(u-a)+s(v-c-br)]
      <= b[(1+b)r-s](u-a) + bs(u-c) - b^2 rs
      <= b(1+b)(r-s)y + b^2 s(s-r)
      <= bs(r-s).

Set z = sqrt(s/r). The required normalized loss is therefore at most

    r b z^2(1-z^2)/[(1+b)(b+z^2)] <= r z^2(1-z)/(1+z) <= g^5.

The first step uses (1+b)(b+z^2)-b(1+z)^2 = (b-z)^2. The second
uses (1+z)g^5-z^2(1-z) = (z-g)^2(z+2g-1). Since A <= L, taking
the largest obstruction over all pairs proves the claim.

### Extremal family

For 0 < z < 1 take q=z^2 and the two original cuts at position p
to be p and q+z(1-p). The adaptive start is r up to r=q, then
(q+zr)/(1+z), obtained by equating the cuts. The height equals the
start. At r=q and r=1 the respective losses are at least

    q(1-t),     (q+z)/(1+z) - q - z(1-t).

These meet at t=2z/(1+z) with loss E=q(1-z)/(1+z). Both signed
losses interpolate on each side of q and at r=0 the worst loss is
zero. Thus this anchor attains E and the opposing slopes force
uniqueness. Taking z=g gives equality in the universal bound.

Lean proves the pair estimate in anchor_pair_bound and the polynomial
optimization in anchor_uniform_bound. For the example, tent_anchor
bounds every feasible height and tent_unique proves rigidity from
the two endpoint constraints. Reflection, normalization and the
assembly of these results are given above. Run python -B minimax_regret.py
to compare the pair formula against the envelope solver, check the
algebraic constant by squaring, and approach equality from rational
z values iterating z -> 1/(1+z) in both orientations.

## Sharp loss and rigidity for a fixed ordered pair of slopes

Keep the orientation above, so A belongs to the shorter unused length
and B = Ab to the longer one. For r > 0 write q = s/r and let

    k = sqrt(b(1+b)) - b,     k^2 + 2bk = b.

Then 0 < k < 1/2. The pair cap has the exact expansion

    Ar bq(1-q)/[(1+b)(b+q)]
      = Ar/(1+b) [k^2 - b(q-k)^2/(b+q)].

Thus the slopes alone give the sharp ordered bound A k^2/(1+b).
For an entire finite cut family take the maximum over opposite signs
and both orders, with zero for an empty maximum. In particular the
equal-slope constant is (3-2 sqrt(2))/2. A loss within epsilon of
the ordered bound forces both

    1-r <= epsilon (1+b)/(A k^2),
    (q-k)^2 <= epsilon (1+b)(b+q)/(Ar b).

There is also rigidity of the cuts. In the normalized notation above,
multiply the difference between the pair cap and the obstruction
(both divided by A) by (1+b)(br+s). The result is

    b[(1+b)r-s](a+y-u) + bs(c+b(s-y)-u)
      + b(1+b)(r-s)(s-y) + s[b(a+x-v)+(c+b(r-x)-v)].

At equality in the ordered bound r=1 and s=k. Every slack has
positive weight, so y=s, u=a+s=c and x=(s+b)/(1+b), v=a+x.
This pins down the active cuts up to translation and scale. Extra
cuts preserve equality for this pair precisely when they allow
these two witness windows at their indicated heights.

For attainment take the preceding tent with independent q and b,
using cuts p and q+b(1-p). Equating the two endpoint losses gives

    E = bq(1-q)/[(1+b)(b+q)],    t = 1-E/q.

Indeed (1+b)t-b = q(1+b)/(b+q) >= 0, so tent_anchor applies,
and tent_unique gives uniqueness. Choose q=k for equality.
Lean proves the combined identity in anchor_slope_deficit, the
penalized inequality in anchor_slope_bound and the length equality
criterion in anchor_slope_tight. The Python checks use b=k^2/(1-2k)
for rational extremizers and test the radical bound by squaring
after checking the sign.

## Exact cap from the two wall heights

Keep both intercepts. In the preceding normalization translate by a
and write q = (c-a)/A in original units, where c is the falling
cut's value at the right wall. The normalized cuts are x and
q+b(r-x). For short and long feasible heights u,v put

    N = (1+b)[br u + s(v-q-br)].

The normalized obstruction is N/[(1+b)(br+s)]. At the long window
we have (1+b)v <= q+br by combining the cuts. At the short window
use both u <= s and (1+b)u <= q+bs. Substitution gives

    N <= min{bs(r-q), bq(r-s)}.

Thus only 0 < q < r can give positive loss. For such q the first
branch divided by br+s increases in s and the second decreases.
They meet at s=q. The exact cap in original units is therefore

    A b q (r-q)/[(1+b)(br+q)].

It grows strictly with r since the cross difference for R > r is
q(1+b)(R-r). Hence use r=1. The Lean lemmas anchor_offset_branches,
anchor_offset_peak and anchor_offset_growth prove these steps.

For each opposite-slope pair orient the smaller wall height first,
reflecting the domain and exchanging the slopes if necessary. The
other orientation gives a nonpositive obstruction. Equal wall heights
or q >= 1 give zero loss. Take the maximum with zero over pairs as
in the finite obstruction formula. This requires only one pass over
the pairs, with no frontier computation. For two cuts the bound is
exact by the tent witnesses above. Additional cuts can reduce the
loss, for example a constant below both cuts makes every anchor optimal.

The offset also gives a computable improvement over the ordered
slope bound. For 0 < q < 1 the saving is exactly
A b (q-k)^2/[(1+b)(b+q)] by the preceding square identity.
The Python verifier compares anchor_pair_cap with the exact solver
on 270 oriented pairs and 810 three-cut extensions.

## Sharp cap with the common peak retained

Let H be the maximum on [0,1] of the minimum of all cuts. This
single point optimization bounds every adaptive window height.
For each oriented pair as above write C = (H-a)/A. Its contribution
to the new upper bound is zero unless a < c < H, and otherwise is

    (c-a)(H-c) / [(1+b)(H-a)].

Take the maximum with zero over the pairs. Computing H by the line
hull takes O(n log n) time, followed by O(n^2) pair comparisons.
No adaptive window frontier is needed.

To prove this, use the same normalized notation and let

    J(r,v) = br u + s(v-q-br) = br(u-s) + s(v-q).

A positive obstruction requires q > 0 by the offset branches and
C > q by the second expression. At unused length one, combining
the two cuts gives (1+b)C <= q+b. Hence the contact length

    R = [(1+b)C-q]/b

satisfies q < R <= 1. For r <= R apply the previous peak and growth
bounds up to R. If r > R then

    J(R,C) - J(r,v) = b(r-R)(s-u) + s(C-v) >= 0.

Moreover J(R,C) = b(Ru-sC) <= bC(R-s), forcing s < R.
The denominator br+s decreases on replacing r by R. At length R
the pair alone attains C at start C, so the previous two-cut proof
applies to this comparison even if other cuts exclude that start.
The resulting normalized cap is

    bq(R-q)/[(1+b)(bR+q)] = q(C-q)/[(1+b)C].

This proves the displayed formula after rescaling. The Lean lemmas
anchor_ceiling_deficit and anchor_ceiling_reduce formalize the slack
identity and positive numerator reduction beyond contact.

The bound is optimal given just this pair and H. Add the constant
cut H to the pair. In normalized coordinates the short window s=q
at start q attains q, and the long window R at start C attains C.
These two constraints force the stated loss. For H <= c or equal
wall heights the zero bound already proves exactness. Whenever
q < C < (q+b)/(1+b), strict growth gives a strict improvement over
the uncapped pair. For example the cuts x, 3/2-x and 5/8 give
loss 1/20 instead of the pair bound 1/12.

Run `python minimax_regret.py` to compare anchor_peak_cap against the
exact frontier solver on the earlier families and on rational
interior contacts with reflected copies. Constant extensions are
checked for equality and interior contacts for strict improvement.

## When does a whole family attain the peak cap?

There is a direct proof that also identifies every positive equality
case. In the normalized coordinates above put t = br, w = 1+b,
D = t+s, d = t+q-wv and J = tu+s(v-q-t). For a positive obstruction
we already know q > 0, and J = t(u-s)+s(v-q) forces v > q.
The pair constraints give d >= 0, u <= s and wu <= q+(w-1)s.

Write E = Dq(v-q)-wvJ. For s <= q expand

    E = q(v-q)d + (q-s)(wv-q)(v-q) + vtw(s-u).

For s >= q regroup the last two terms to get

    E = q(v-q)d + (s-q)[vd+(w-1)vq+q(v-q)]
        + vt[w(s-u)-(s-q)].

All terms are nonnegative. Since t > 0 and v > q > 0, equality
requires and suffices for s = q, u = s and d = 0. Finally

    v[Dq(C-q)-wCJ] = C E + D q^2 (C-v).

Thus equality in the ceiling bound also forces v = C. The Lean
theorems anchor_height_rigidity and anchor_height_transfer prove
these two steps over an ordered field.

In original units, take any pair maximizing the positive peak cap.
Orient it so the lower wall is on the left. The two required windows
and heights are

    [(c-a)/A, 1]                      at c,
    [(H-a)/A, 1-(H-c)/B]              at H.

Indeed the short start must be at least u = s and cannot exceed s.
At the long window d = 0 forces the rising and falling endpoint
constraints to coincide. Both intervals lie in the domain since H
is feasible. Conversely, if every cut clears these heights at both
endpoints, affinity gives feasibility throughout. The pair itself
limits the short height to c and the peak limits the long height to
H. These windows therefore give the matching lower bound by the
two-row obstruction formula. Necessity follows by taking a maximizing
obstruction in the finite formula and applying rigidity to its pair.

The function anchor_peak_witness returns such intervals in the
original orientation. It checks all tied maximizing pairs until one
succeeds. With k ties the cost is O(n^2 + kn) including the peak
computation. A missing witness at positive cap proves strictness.
Run python minimax_regret.py for comparisons with the exact solver
on all 680 unordered triples with repetition from the integer grid
of intercepts -1 through 1 and slopes -2 through 2.


## Searching anchor switches without expanding the knot table

For N cuts and K frontier knots, the anchor step now uses O(N+K)
space and O(N log²(NK+2)) rational operations after the frontier
sweep. The previous Cartesian product remains as a test oracle.

Write the knots as (h_i,v_i) in increasing width order. The drops

    d_i = (v_i - v_{i+1}) / (h_{i+1} - h_i)

are nondecreasing by concavity. For a fixed cut (a,b) put c=min(0,b).
The excess at knot i+1 minus the excess at i is

    (h_{i+1} - h_i) (c + d_i - bt).

Thus the minimum over knots moves forward as t increases for b>0
and backward for b<0. In activation order, the switch times
(c+d_i)/b are sorted in both cases. Lean's anchor_secant_test
proves the adjacent comparison. A constant cut always uses knot zero
because the frontier is nonincreasing.

Let F be the minimum excess over all cuts and knots. Search separately
for the leftmost and rightmost maximizers of this concave function.
At an interior probe t, move right for the leftmost search exactly
when the left derivative is positive. For the rightmost search move
right when the right derivative is nonnegative. Indeed the left
derivative is the largest slope among tight lines and the right
derivative is the smallest. These rules preserve the outward support
at an exact endpoint hit. Probes at or beyond a domain boundary
always retain the side inside the domain.

Each cut stores a contiguous range of surviving knots. Probe a
weighted median of the middle switches, weighting each range by its
number of remaining switches. Binary search within each range gives
the active line on the desired side of the probe. After deciding
direction discard all switches on the excluded side, including ties.
Remaining switches lie strictly inside the new search bracket, so
previous discards cannot affect an interior derivative query.
At least half the weight loses at least half its switches each round.
Hence O(log(NK+2)) rounds suffice, each using one sort of at most N
entries and O(N log(K+1)) work for binary searches.

Finally solve the ordinary lower envelope on the at most 2N surviving
lines. At an interior left endpoint the outside slope is strictly
positive, and at an interior right endpoint it is strictly negative.
The retained lines therefore exclude every exterior point. For a
singleton optimum they also pin the value there. On a nontrivial
plateau the value must be zero since only width one or a constant
cut can give a horizontal line, and each has nonnegative excess.
A cut tight at width one supplies a zero line. Its minimum over knots
is zero throughout the plateau. By monotonicity of its slopes, this
cut retains a horizontal support at the right endpoint for b>0
or the left endpoint for b<0 (and everywhere for b=0).
Lean's anchor_compression proves the final level-set equivalence
given endpoint feasibility, exterior supports and value witnesses.
The discrete search and its running time are argued here.

Run python -B minimax_regret.py to compare both the loss and the
entire optimal interval with the product oracle. The larger fixtures
use tangents of 2cx-x² at equally spaced nodes, varying the center c
and adding an optional constant ceiling to create a flat prefix.

## Checking an anchor interval without repeating the search

Given a proposed loss L and interval [l,r], check_anchor_span rebuilds
the frontier and tests the floor y = -L at each endpoint. It shares
the frontier construction with the solver, but uses neither switch
coordinates nor its pruned rows. For a fixed cut (a,b) and anchor t
the sequence being minimized is

    E_i = a + b t + (min(0,b) - b t) h_i - v_i.

Its consecutive differences divided by the positive knot spacings
are nondecreasing by concavity of the frontier. The raw differences
need not be monotone on a nonuniform grid. Their signs suffice.
The first edge with E_i <= E_(i+1) gives the first minimizer, and
the first strict increase gives the last (default to the final knot).
Lean's anchor_knot_floor proves the floor test once the comparison
split holds. Since b(1-h_i) varies monotonically, the two minimizers
capture both extreme slopes even across a long tie.

At l>0 require a tight positive slope, and at r<1 a tight negative
slope. These exclude all exterior points. They are necessary because
otherwise every tight line stays above the floor on a short exterior
interval, and finitely many slack lines remain slack there too.
For l=r any tight line pins the value. For l<r require a horizontal
tight line at l. Necessity follows by taking a line tight at the
midpoint. Its two endpoint values average to y and neither falls
below y, so both equal y. Lean's anchor_span_certificate proves
sufficiency for arbitrary affine families. The binary searches and
frontier construction remain Python code.

After building K knots the check takes O(N log(K+1)) rational
operations for N cuts. The regression tests perturb the loss in
both directions and try the full domain and both singleton endpoints
to distinguish optimal points from the complete optimal interval.

## Inverting a loss budget by projecting frontier edges

For a prescribed absolute loss budget B, attack_quota_anchor_budget
returns the entire feasible anchor interval or None. In the two-cut
fixture with lines -2/5+t/2 and 1/5-t, the minimum loss 4/45 forces
t=2/9. Allowing loss 1/10 expands this to [1/5,1/4].

Write v(h) for the adaptive margin at width h. Negative budgets
fail at full width, where every anchor has loss zero. For B >= 0
discard that knot and all constant cuts. For a remaining cut (a,b)
put c = a + min(0,b) + B and take x=t for b positive or x=1-t
for b negative. The worse window endpoint gives exactly

    |b| x >= d(h) = (v(h)-c)/(1-h).

Checking knots suffices since the unnormalized slack is affine on
each edge, including the final edge to width one. To maximize d,
project each edge [h,k] with k<1 to width one. For slope s put
P = v(h)+s(1-h). Then

    (d(k)-d(h))(1-h)(1-k) = (P-c)(k-h).

Adjacent projections are ordered because the lines share a knot
and their slopes decrease. Thus the first edge with P <= c gives
a maximizing left knot. With no such edge take the last retained
knot. This includes a single retained knot and arbitrary ties.
The same sorted array of -P works for both signs and every budget.
After frontier construction the cost is O(K + N log(K+1)) rational
operations and O(K) extra storage for projections.

Lean proves projection order, the two weak comparisons including
ties, and reduction to the peak in anchor_projection_order,
anchor_demand_step and anchor_budget_wall. The frontier and binary
search remain in Python. The regression suite checks the minimum
budget against the minimax solver and larger budgets by directly
clipping both endpoint constraints at every knot.

## How much does a guaranteed anchor interval cost?

Use attack_quota_anchor_band with length d in [0,1]. It returns
the least worst loss V(d), all optimal left endpoints, and binding
knot/cut witnesses. The adaptive comparator still chooses freely at
each width. The fixed anchor may be anywhere in [x,x+d].

For the two cuts above, d=2/5 costs 8/45 and forces the band
[2/45,4/9]. Indeed the losses from the first cut at width zero
and the second at width 3/5 are 1/5-x/2 and 2(x+d)/5.
They meet at the stated start. The other knot constraints are
weaker there (including zero loss at width one).

At knot (h,v), signed excess for cut (a,b) becomes

    a + min(0,b) (h + d(1-h)) - v + b(1-h)x.

This follows by taking the worse endpoint twice, first in the
window and then in the band (anchor_band_row). Thus negative cuts
translate their entire switch list left by d. Search on [0,1-d]
with the same ordering and complexity as for a single anchor.
Rescale only the final hull to the unit interval, so even d=1
requires no division by the domain length.

If budget B admits [l,r], its feasible starts are [l,r-d], empty
when d exceeds r-l (anchor_band_budget). In particular V stays
at V(0) exactly through the length of the original optimal span.
V is convex and piecewise linear since its epigraph is the projection
of the finite linear inequalities in (x,d,B), including the domain.
It therefore increases strictly beyond the initial plateau.

More quantitatively, suppose two tight losses have slopes -p and q
in the anchor, p,q positive. Moving the start from x to z and growing
to length e>d forces loss increases of at least p(x-z) and
q(z+e-x-d) respectively. Weight by q and p to cancel relocation.
Lean proves (p+q)(V(e)-V(d)) >= pq(e-d) in anchor_band_growth
given those two bounds. The example attains this rate 2/9 from
d=0 through 2/5 by convexity and equality at both ends.

Regression checks compare the implicit search with a full hull over
both band endpoints and both window endpoints at every knot. They
also invert the returned loss independently with the budget solver.

## The entire band frontier in one sweep

`attack_quota_band_frontier` returns the vertices (d,V(d)) in order.
For example, the abstract cuts (1,9), (4,-8), (2,-5) give

    (0,18/91), (9/56,9/14), (5/14,10/7), (2/3,125/42), (1,79/14).

Thus even three cuts can give four distinct marginal costs.

At budget B each knot imposes s t >= g-B on a single anchor t,
where s = b(1-h) and g = v-a-min(0,b)h. Zero slopes impose a
constant budget floor. Positive slopes contribute lower walls
(g-B)/s and negative slopes upper walls. Include 0 and 1 as domain
walls. Write L for the maximum lower wall and U for the minimum
upper wall. Even when the span is empty, its signed width U-L
gives the correct feasibility test U-L >= d for every d >= 0.

Merge the activation times of L and U. Keep each encountered pair's
affine difference c+mB globally. Every such difference dominates
U-L everywhere, and at each B at least one equals it. This also
explains why intermediate pairs at simultaneous switches are harmless.
Lean's band_sparse_pairs proves this reduction given active witnesses.
All m are positive except for the constant domain difference 1.
So V is the upper hull of the floor and lines (d-c)/m
(band_inverse_row), restricted to [0,1]. With P cut/knot pairs
the two wall hulls have at most P+2 pieces combined. Merging adds
at most P+1 differences, giving O(P log(P+1)) rational operations
and O(P) space after knot construction.

Tests compare each vertex and segment midpoint to the fixed-length
solver. This checks the entire interpolant under convexity. The chord
minus the true value is concave and nonnegative between matching
endpoints. If positive anywhere inside, interpolation with the
opposite endpoint makes it positive at the midpoint too.

## A nested optimal policy for every band length

`attack_quota_band_policy` augments each vertex with the leftmost
optimal start L(V(d)). For the three cuts above the starts are
9/182, 0, 0, 0, 0. Interpolate triples between consecutive vertices.
The first band expands both ways until its left endpoint reaches 0.

To see why no extra placement knots are needed, consider a rising
edge V(d) = a + b d. Its defining wall pair gives

    x + p V = A,    x + d - q V = C,    p,q >= 0, p+q > 0.

Indeed the width bound is tight, so every feasible start must
attain both walls, even at a switch. Any competing start at the
same length and budget W must satisfy the first relation with >=
and the second with <=. Subtracting gives W >= V, with a unique
start at equality (Lean band_pair_unique). Increasing d by D moves
the left endpoint by -p D/(p+q) and the right by q D/(p+q)
(band_pair_nested). On a constant edge the leftmost start is fixed.
Thus the bands nest across the whole curve. A second traversal of
the lower hull in increasing budget order recovers these starts
within the original time and space bounds.

`check_band_policy` assumes the adaptive window knots and checks
the rest directly in O(P) operations per vertex. Feasibility and
shared equalities interpolate by band_row_segment. A common tight
constant row proves a flat edge. Otherwise the checker requires
a common tight row on each side, allowing a domain wall. Both
domain walls cannot persist together over distinct lengths.
This rejects even feasible chords that skip a genuine corner.

## Pooling bands and detecting unique length allocations

For convex policies V_i on [0,1], minimize the sum of losses subject
to sum d_i = D. Each edge offers its width at its slope per unit.
`pool_bands` merges the sorted edge streams, breaking ties by band
index. Taking the first D units respects each policy's edge order.
The last slope taken (first slope at zero) gives a supporting price p.
For k policies and E edges this takes O(E log(k+1)) time and O(k)
extra space. As D grows each local length increases weakly, so the
canonical placements remain nested.

At any feasible allocation, the loss is at least

    p D + sum_i min_d (V_i(d) - p d).

The merge achieves equality. Lean's `band_pool_support` proves the
blockwise equality criterion by summing nonnegative reduced costs.
Changing a block strictly above or below p incurs a positive penalty.
Within a band, the minimizing lengths form an interval [a_i,b_i]
whose endpoints are the first and last minimizing knots, even with
several consecutive equal slopes. Thus all optimal length vectors
form the intersection of this box with the total constraint.

`pool_band_ranges` projects that intersection in one additional scan.
Write R = D - sum a_i and S = sum b_i - D. Band i can attain exactly

    [max(a_i, b_i - S), min(b_i, a_i + R)].

Indeed after choosing x = d_i - a_i the other bands must absorb R-x
within their combined capacity. Lean's `tieFill_range` proves this
is sufficient by filling one capacity at a time. `tie_projection`
gives the four inequalities above. All intervals collapse precisely
when the length vector is unique. This leaves open any freedom in
placing a band at its chosen length.

For example take two identical policies V(d) = max(0, 2d-1).
At D = 5/4 each band ranges from 1/2 to 3/4 at total loss 1/2.
Both cannot take their upper endpoint together. At D = 1 both
must take 1/2. The Python test enumerates all 56 unordered triples
of two-edge policies with half-unit widths and slopes from {0,1,2}.
At quarter-unit totals each sliced box vertex has at most one
coordinate away from a box endpoint, so it lies on the test grid.

## Group totals under a loss budget

Fix total length D and split the k policies into a group I and its
complement J. Write P and R for the two pooled minimum loss functions,
using value zero at total zero for an empty pool. The exact cost of
requiring group length x is

    C(x) = P(x) + R(D-x),    max(0,D-|J|) ≤ x ≤ min(D,|I|).

Every allocation costs at least this much by restriction. Conversely,
concatenate the two independent `pool_bands` answers at x and D-x to
attain equality, including the start positions. Thus this projection
retains information about simultaneous attainability lost by adding
individual ranges.

Read the sorted marginal blocks of I forwards and those of J backwards.
Reflect J's knots at t to D-t and negate its slopes. Clip both streams
to the displayed domain. Between successive events the slope is p-q,
where p and q are the current prices in I and J. Both kinds of events
increase this difference weakly. The two pool support inequalities add
to give

    C(y) ≥ C(x) + (p-q)(y-x).

Lean's `pool_transfer_support` also proves equality requires both
supports tight. Every edge line supports globally and touches throughout
its edge, so their maximum recovers C. The singleton domain needs only
one cost evaluation. For E input edges, `pool_group_profile` takes
O(E log(k+1)) operations and O(E) storage, merging simultaneous events
and dropping redundant collinear knots.

For budget B below the cheapest knot the answer is empty. Otherwise
each negative slope gives a lower bound on x at its line's intersection
with B, each positive slope an upper bound. A horizontal line passes
the test at the cheapest knot and hence everywhere. Intersect these
walls with the domain to get the full closed sublevel interval in one
scan (`pool_group_budget`). Lean's `pool_budget_line` and
`pool_budget_profile` prove this equivalence given the supporting lines,
their contacts and a feasible pivot. Stream construction remains a
paper argument.

There is a sharp stability consequence. Let [a,b] minimize C with
value m. On the left, if present, let g be the magnitude of the last
negative slope. Then C(x)-m ≥ g(a-x) for x ≤ a, with equality along
the entire adjacent edge. The first positive slope gives the symmetric
bound on the right. Thus each side's best linear penalty is the price
difference for the first transfer away from the optimal interval.

For example take four policies V(d) = max(0,2d-1), D = 2 and two
bands in I. Then C(x) = 2|x-1| on [0,2]. A budget of 1/3 permits
exactly [5/6,7/6]. Summing the two individual upper bounds would
incorrectly allow 4/3, spending the same slack twice.

Run `python minimax_regret.py` for the 56 triples above, all 13 totals
and each two-band group. At fixed quarter-grid group length each subpool
again has quarter-grid vertices. The test compares the profile with
these constrained minima and intersects all chords between projected
minima with several budgets, including an excess of 1/7.

## Minimum budget for a prescribed width

For width h in the domain length, pool_group_reserve requires every
left bound x+uB plus h to lie below every right bound y+zB.
Include constant domain endpoints. Convexity makes these supporting
line constraints sufficient for the entire interval. Apart from the
constant pair, z-u is positive, so the least B is the maximum of the
profile minimum and all (x+h-y)/(z-u). This also proves convexity in
h. Subtract h from the right sublevel endpoint to obtain all starts.

## Uniform scale at every prefix length

After the root shifts in error_rays.py the first k normalized entries
are the first k ordinary moments of the outside probability law. At
root a the load function is F(x)=c/(x-a), where c is the facet sign
divided by the root polynomial derivative at a. For any k outside
nodes with monic polynomial P, interpolation by L of degree below k gives

    F(x)-L(x) = c P(x) / ((x-a) P(a)).

Multiply by x-a and check the k nodes and a. Thus the sign test in
prefix_scale.py certifies an upper polynomial on the whole outside
grid. Its expectation is fixed by the prefix and attained by the
nonnegative inverse moment law on those nodes. Such a basis exists
even at boundary data by linear programming duality. The majorant
polyhedron has no lines by Vandermonde rank, so an optimal vertex
exists. Its tight nodes support a primal optimum and number exactly k
by the remainder identity. Taking the least weight over positive
maximal load gives the sharp common scale, with an attaining law.

## Goodman inequality for a two-parameter univalent composition family

Here the target is Goodman.Core.Conjecture in the sense of the
Goodman namespace in research/five-codex at 3be1735. Take complex
a,b with |a|,|b|<=1, g(z)=z/((1-az)(1-bz)), and f=P(g) for any
nonconstant polynomial of degree at most p. Cross multiplication
reduces g(z)=g(w) to (z-w)(1-abzw)=0. Thus g is univalent on the
open disk and f is at most p-valent there.

Write A(n,j)=[z^n]g^j. Its first p rows and columns form a unit
lower triangular matrix. By solving for the coefficients of P,
the coefficient multiplying [z^k]f in [z^n]f, n>p, is the
determinant obtained by replacing row k by row n. Move this row to
the end and expand away the triangular prefix. The multiplier is
(-1)^(p-k) times the minor with rows k+1,...,p,n and columns k,...,p.

Every such minor has nonnegative coefficients in a,b. Use east
and north lattice steps from (j,1-2j) to (n,0), weighting horizontal
steps on odd levels by a and on even levels by b. Vertical steps
have weight one. The path sum is A(n,j), since each of the 2j
levels admits any number of horizontal steps. In the determinant
expansion switch tails at the first shared vertex in topological
order, using the least pair of source labels there. This cancels
intersecting families. Disjoint paths preserve source order since
the path from a larger index enters the smaller source's level
strictly to its right and cannot cross it. Only positive terms remain.

Consequently the absolute multiplier is bounded by its value in
modulus at a=b=1. There A(n,j)=binom(n+j-1,2j-1), and inverse
substitution gives B(j,k)=(-1)^(j-k) k/j binom(2j,j-k) by Lagrange
inversion. Write D(p,k,n) for Goodman's weight

    2k (n+p)! / ((p+k)! (p-k)! (n-p-1)! (n^2-k^2)).

With D(k-1,k,n)=0, direct cancellation gives
D(p,k,n)+D(p-1,k,n)=A(n,p)|B(p,k)|. Telescoping the signed
matrix product proves the asserted weight exactly. Summing against
the absolute input coefficients proves the conjectured inequality
for this family. The weights are individually sharp by prescribing
the first p coefficients to be a coordinate vector at a=b=1.

two_pole.py checks 1496 polynomial rows by inverse substitution,
also expanding the determinants independently through size six.

## Sharp uniform denominator degree for rational rows

Suppose f=P/Q, deg P<=p, Q(0)=1 and Q has no zeros in the open
unit disk. The Goodman bound for every n>p holds uniformly over
these fractions of denominator degree at most d precisely when

    binom(d,p) <= D(p,1,p+1).

This statement does not assume valency. In particular all nonconstant
rational maps of degree at most p satisfy both the valency hypothesis
and the conclusion, since P-wQ has at most p zeros. Above degree p
the cutoff is for the full rational class only.

Factor Q=product(1-a_i z), |a_i|<=1, padding with zero parameters.
Subtract the constant term of f first. For prescribed input b_k the
corresponding numerator is z^k times Q truncated after degree r=p-k.
Thus with m=n-k the multiplier is the alternating sum of e_i h_(m-i)
for i=0,...,r, where e and h are elementary and complete symmetric
polynomials. In each monomial partition its multiset between i distinct
marked indices and the remaining multiset. Toggle one occurrence of
the least index between marked and unmarked. This cancels everything
except terms with r marked indices excluding the least index. All have
sign (-1)^r. Their absolute sum at all parameters one is

    H = sum_j binom(d,j) binom(m-1,j-1) binom(j-1,r)
      = binom(m-1,r) binom(d+m-r-1,m).

Here j counts distinct indices and the second equality is Vandermonde.
So H is the exact uniform multiplier norm. Taking n=p+1,k=1 gives
the necessary cutoff, attained by truncating z(1-z)^d.

For sufficiency p=1 gives H<=n directly. Otherwise we can increase
d to at least p. The cutoff forces d<=2p-1 since

    D(p,1,p+1)/binom(2p,p) = 2(2p+1)/((p+1)(p+2)) < 1.

At fixed k the ratio H/D changes from n to n+1 by the factor

    (d+n-p)(n+k+1) / ((n+p+1)(n+k)) <= 1.

Indeed n+p-1 <= 2(n+k). At n=p+1 put c=2p-d. The ratio changes
from k to k+1 by k(p+k+2)/((k+1)(p+k-c)). This is at most one
exactly when k(c+1)<=p-c. Thus the maximum occurs at an endpoint,
where the assumed cutoff and d/(2p)<=1 suffice respectively.
rational_rows.py checks the first forty cutoffs and compares small
rows to direct alternating convolution.

## Sharp pole radius for every denominator degree

Allow arbitrary d and require every reciprocal root to have modulus
at most rho in [0,1]. The exact uniform test is

    rho^p binom(d,p) <= D(p,1,p+1),     rho d <= 2p.

Indeed the hook multiplier acquires the factor rho^(n-k) by
homogeneity, with equality for coincident reciprocal roots rho.
Both endpoint tests are therefore necessary. For d<p enlarge to p,
where both tests still hold. Take rho positive, as zero is trivial.

At fixed k the successive ratio in n above, including rho, is
largest over k at k=p and there equals rho(d+n-p)/(n+p).
This is at most one by the second test and rho<=1.
At n=p+1 the successive ratio in k is at least one precisely when

    k(p+k+2) - rho(k+1)(d-p+k) >= 0.

The quadratic is convex and starts nonpositive at zero. Its linear
coefficient when d=p is positive. Thus on positive k the signs can
only pass from negative to positive, so the two endpoints suffice.
This includes p=1, where they coincide.

## Finite exact test for unequal reciprocal-root bounds

Allow |t_i|<=x_i<=1 independently in Q=product(1-t_i z), with
the same numerator hypothesis. Put S=sum x_i, a=n-p and r=p-k.
The exact absolute multiplier after the earlier cancellation is

    T_a = sum_i x_i e_r(x_(i+1),...,x_d) h_(a-1)(x_i,...,x_d).

Indeed classify each surviving monomial by its least index i,
remove one copy of that index and its r distinct marked indices,
and allow arbitrary repetitions in the remaining multiset. All
terms have the same sign, attained for t_i=x_i. Every test
T_a<=D(p,k,p+a) is necessary by the truncated numerator example.

First check a=1 for every k. Here T_1=e_(r+1), so S<=2p.
For any suffix y of x count each degree-a monomial once per
occurrence of each variable. This gives

    a h_a(y) = sum_{|v|=a-1} y^v sum_i (1+v_i)y_i
             <= (S+a-1) h_(a-1)(y).

Consequently a T_(a+1) <= (S+a-1) T_a. Meanwhile

    a D(p,k,n+1)/D(p,k,n)
      = (n+p+1)(n^2-k^2)/((n+1)^2-k^2) >= a(n+p)/(a+1).

The fraction decreases with k and equality holds at k=p.
For k=p itself T_a=h_a(x), so the same occurrence count one
degree higher proves propagation directly using S<=2p. This
settles p=1. For p>=2 the first test at k=p-1 implies

    S(S-1) <= 2 e_2 <= 2(p-1)(2p+1) = 2p(2p-1)-2,

using sum x_i^2<=S. Hence (2p-S)(2p+S-1)>=2. Check all
multipliers through the first positive a satisfying

    (a+1)(2p-S) >= 2p-1.

This terminates by a=ceil((2p-1)(4p-1)/2), independently of d.
From that point S+a-1<=a(n+p)/(a+1), proving propagation.
unequal_rows.py compares this test against direct convolution
and checks the growth inequalities using integer scaling.

### Interior radii

Set M=max x_i (zero for the empty list). The occurrence count
uses only sum v_i y_i <= (a-1)M. Therefore the stopping test becomes

    (a+1)(2p-S+(a-1)(1-M)) >= 2p-1.

The left side is increasing after the first tests pass. For M<1
the stopping index is at most ceil(sqrt(1+(2p-1)/(1-M))) even
without using the positive lower bound for the gap. For example,
p=10 and 39 half radii give S=19.5 and stopping index 6 instead
of 37 (independently of whether the initial tests pass).

For an individual column r=p-k>0, stop even earlier by replacing
a+1 on the left by a+r+1. Indeed the exact scaled D ratio is

    (a+r)/(a+r+1) * (2p+a-r/(2p+a+1-r)).

Subtract S+(a-1)M and multiply by a+r+1. The result equals

    (a+r+1)(2p-S+(a-1)(1-M)) - (2p-1)
      + r(2p+1-2r)/(2p+a+1-r).

The last term is positive. The first term increases, so every
later inequality follows once it reaches 2p-1. Column r=0 still
needs just the first test by direct complete symmetric growth.

### Exact propagation cutoff

Keep the positive correction. Write b=a+r+1, d=2p+a+1-r,
c=r(2p+1-2r), g=2p-S+(a-1)(1-M). Once bg+c/d >= 2p-1,
we have bg >= 2p-1-c/d > r > c/d since c/d < r <= p-1.
As b <= d, increasing a by one gains at least g in bg and
loses only c/(d(d+1)) < g in the correction. Thus the very
first successful exact ratio test suffices. The script also
checks propagation directly against successive Goodman bounds.

### Streaming the hook columns

For fixed a the ratio D(p,k,n+1)/D(p,k,n) increases as r=p-k
increases. Indeed (n^2-k^2)/((n+1)^2-k^2) decreases with k.
The required growth bound is independent of r. Thus the stopping
indices for r=1,...,p-1 are nonincreasing. After the first row
passes we can stop computing columns as soon as one of these
indices equals one.

Write T(a,r) for the hook multiplier. Splitting off the final
term in the alternating convolution gives

    T(a,0)=h_a,   T(a,r)=e_r h_a - T(a+1,r-1).

With A the largest stopping index, h through degree A+p-1 suffices.
The admissible routine keeps just the current column and the two
symmetric arrays, using O(A+p) integer storage apart from the
input. The test harness compares its decisions with the independent
suffix expansion and direct convolution.

### Locating the first successful index

For g0=2p-S>0 start with H=ceil((2p-1)/g0). This is a successful
index even after dropping the positive correction. Binary search
on [1,H] applies because success persists. Reuse the last column's
answer as the next upper endpoint. This takes O(p log(1+H)) ratio
comparisons. The harness checks the preceding ratio fails whenever
the reported cutoff exceeds one, using the factorial formula for D.

### Exact truncation for the rolling recursion

After the first row, discard columns with stopping index one.
For the remaining columns, let A_r denote the stopping index.
Work backwards with E_r=max(A_r,E_(r+1)+1), starting with
E_last=A_last. Then E_0=max_r(A_r+r) suffices for the complete
symmetric array. Indeed each update reads only h_a and the
previous entry at a+1. This is the least upper index required by
this recursion because tracing any terminal entry back r steps
reaches h_(A_r+r). The separately computed elementary array
through p remains sufficient even if E_0<p.

For p=3 and six radii .84 the input passes, with A_1=A_2=2.
Stopping the complete symmetric array at A_1+1=3 would omit
h_4 from T(2,2). The dense-radius tests include this case and
equal-sum alternating perturbations through p=10.

### Exact rejection witnesses

first_violation returns (k,n,L,D) on failure in traversal order.
It checks the entire initial row first. L and D are the hook and
Goodman bound multiplied by scale^(n-k), so L>D certifies the
failed inequality with integers. The harness recomputes L directly
by alternating convolution at every returned index. A successful
test returns None by the propagation argument above.

### Bracketing a common dilation

Every hook T(a,r) is homogeneous of degree a+r with nonnegative
coefficients. Thus the admissible common factors in [0,1] form
a closed initial interval. radial_interval brackets its endpoint
on the grid of denominator 2^bits, testing a grid point j using
integer numerators j*x_i and denominator scale*2^bits. A failed
upper endpoint comes with the violated column, row and scaled
integer values. For (1,.9,.8) repeated seven times and p=7 the
endpoint lies between 2549020883 and 2549020884 in units of
2^-32. The upper witness is k=1,n=8. If the full input passes,
the returned interval is the singleton {1}.

### Exact radial endpoint

radial_exact starts at multiplier one and intersects the first
row constraints. Each bound is a root (N/D)^(1/m), m=n-k,
with N the scaled Goodman bound and D the undilated hook. Compare
roots by positive integer cross powers. A zero hook cannot lower
the candidate. In each remaining column test the growth ratio
at the current candidate by raising both sides to m. Once the
ratio succeeds it propagates there and at every smaller factor
because the left side scales linearly. Otherwise intersect the
next hook constraint and continue. All discarded larger factors
already fail a tested inequality. Termination follows from the
strict first-row gap for p>=2 at the initial candidate, which
can only improve under later reductions. The p=1 column requires
no further tests.

For seven copies of (1,.9,.8) at p=7 the exact endpoint is
(14300000000/551367688311)^(1/7), attained at k=1,n=8.

### Checking an endpoint without replaying the minimization

verify_endpoint fixes the proposed algebraic multiplier and
checks every column by positive suffix sums. To advance h_j
on every suffix, scan backwards accumulating x_i h_j(x_i,...).
The accumulator at i equals h_(j+1)(x_i,...) by classifying
monomials by least index. The ratio test stops the scan for
each column at the fixed multiplier. Require equality at the
claimed limiting row unless the interval ends at one. A strictly
smaller multiplier passes feasibility but cannot supply equality,
while a larger one violates a row. Tests perturb the numerator
by one in both directions for the seven-copy example.

### Linear suffix construction

Before processing index i in descending order maintain the
elementary coefficients through degree r of the strictly later
variables. Read x_i times coefficient r before multiplying by
1+x_i z. Updating coefficients in descending degree makes this
an in-place operation. This constructs the full weight vector in
O(d(r+1)) integer operations instead of rebuilding d suffixes.
The harness compares every weight with the original suffix
calculation and checks equal-radius limiting hooks at d=4096
against binom(a+r-1,r) binom(d+a-1,a+r).

### Dimension-free storage for equal inputs

For d unit radii the hook at (a,r) equals
C(a+r-1,r) C(d+a-1,a+r). Indeed the suffix sum is
sum_j C(j,r) C(j+a-1,a-1) over j=0,...,d-1. Factoring
C(a+r-1,r) leaves the hockey-stick sum. Dividing successive
hooks and comparing with the Goodman ratio cancels the factor
(a+r)/(a(a+r+1)). At candidate radius x the remaining test is

    x(d+a) <= 2p+a-r/(2p+a+1-r).

Its slack increases with a for x<=1. A successful test therefore
ends the column and remains valid when x decreases. If x<1
the increasing linear term ensures termination. For x=1 and
d<2p the inequality already holds. At d=2p the r=0 test holds
and r=1, if present, reduces x below one by its first hook.
For d>2p the first r=0 constraint already reduces x. Columns
r>=d vanish. equal_endpoint uses only integer powers and
binomials, with no array of size d. The script compares exact
roots with the general solver for p through 12 and d through
3p and checks a trillion inputs at p=1.

### A single sharp uniform test

In the two-endpoint criterion the mass test is redundant.
If d<=2p it is automatic. Otherwise

    binom(d,p) (2p/d)^p >= binom(2p,p),

since each factor 1-j/d increases with d. Meanwhile

    D(p,1,p+1)/binom(2p,p) = 2(2p+1)/((p+1)(p+2)) <= 1

by p(p-1)>=0. Thus the first test forces rho<=2p/d. This
proves the exact endpoint is the smaller of one and the p-th
root of D(p,1,p+1)/binom(d,p), taking one when d<p. The
equal_endpoint routine now computes just this row. The previous
equal_by_growth algorithm provides an independent check.

### Bounded recurrence for grouped radii

For groups (x,d), form D(z)=prod(1-xz) with one factor per group
and N(z)=D(z) sum d x/(1-xz). Multiplicities enter only in N.
Then D H'=N H for the complete symmetric series and
D(-z) E'=N(-z) E for the elementary series. For k=j-1-i the
weights on h_k and e_k in the equations for j h_j and j e_j are
respectively N_i-k D_(i+1) and (-1)^i (N_i+k D_(i+1)).
The opposite derivative signs matter already at j=2.
After quadratic setup in the group count, each further degree
costs at most one pass over the groups in arithmetic operations.
The endpoint routine retains both series across cutoff extensions.
