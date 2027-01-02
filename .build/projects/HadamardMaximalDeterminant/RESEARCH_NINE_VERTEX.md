# Order 23 via a rank-one shift and row compression

The reference is the tree immediately before commit 0e1bb6c, specifically
RecordAttenuation.lean and GeneralParityEnergy.lean in Hadamard/Bounds.
The current main snapshot lacks those modules. The Lean development here uses Init
alone and proves the arithmetic implications of the matrix estimates
below. The derivations of the estimates are on paper.

Let G be the positive definite Gram matrix of a sign matrix beating
D = 2^22 * 662671875 in absolute determinant. Switch rows to make all
negative-entry counts even, so every Gram entry is 3 mod 4. Write

    G = 24 I - J + 4 K,    J = u u',    u = all ones.

K is integral symmetric with zero diagonal. Over unordered pairs set
s = sum k, t = sum k(k-1)/2, m = sum k^2 = s + 2t.
Then T = u' G u = 23 + 8s. Since det H <= 24^23 by Hadamard, the shifted lower bound below and T = 7 mod 8 already give T >= 87 (initial_min), hence s >= 8.
The historical coupled budget gives 2T + 16(4t) <= 2086, or s + 4t <= 127.
Only the scan needs this upper budget.

## Shifted determinant

Take H = G + J. By the determinant lemma and Cauchy-Schwarz,

    det H = det G (1 + u' G^(-1) u) > D^2 (1 + 529/T).

Write x for an eigenvalue of K/6. Each x > -1, their sum vanishes,
and their squared sum is m/18. Thus x <= sqrt(2m)/6. For x > -1,

    x - log(1+x) = x^2 integral_0^1 v/(1+vx) dv
                 >= x^2 / (2 + 4x/3).

Indeed apply Jensen to the reciprocal under density 2v, whose mean is
2/3. Sum using the common upper bound for x in the denominator. This gives

    det H <= 24^23 exp(-m/(36 + 4 sqrt(2m))).

Since (m+10)^2 - 32m = (m-6)^2 + 64, the exponent's magnitude is at
least m/(46+m). Using exp(y) >= 1+y yields the strict necessary test

    D^2 (T+529) (46+2m) < 24^23 T (46+m).

The Lean theorem shifted_min proves T >= 111 from this test and m >= s >= 8.
The Python scan uses the stronger square-root expression, rounding the root
up and taking the degree-six Taylor lower bound for the positive exponential.
Of 1860 pairs (s,t) in the budget, 1482 pass this necessary test.
At T = 111 only t = 0 passes, forcing K to be a simple graph with 11 edges.

## Individual rows

Fix a row with signed sum r and off-diagonal sum of squares E.
Pivot on its diagonal 23. The Schur complement S has trace 506 - E/23.
The all-ones direction on the remaining 22 coordinates has Rayleigh quotient

    a = (T - r^2/23)/22 = q/506,    q = 23T - r^2.

This follows by subtracting (r-23)^2/23 from T-2r+23 before dividing
by 22. Use an orthonormal basis starting with that direction, apply
Hadamard's inequality to S and AM-GM to the last 21 diagonal terms.

    D^2 < det G <= 23 a ((506 - E/23 - a)/21)^21.

Clearing denominators gives the Lean bound and threshold. Both q and the
residual trace are positive, so natural subtraction is exact here.
With d = row sum of K and p = row sum of k(k-1)/2,

    r = 1 + 4d,    E = 22 + 8d + 32p >= 2r + 20.

The Lean theorem improved_min independently excludes T = 87 by forcing
every r <= 1. For the scan, p <= t and p >= max(0,-d,d-22) by summing
the integer inequalities k(k-1)/2 >= 0, -k, k-1 separately.
At T = 111 the row scan forces d <= 4. Combined with the shifted test,
the remaining case at this total is a graph of maximum degree four.
These are necessary conditions only. The next argument excludes this entire case.

## Third moment and degree variance give T >= 143

This deduction uses neither the historical budget nor the row filter.
By shifted_min it suffices to exclude 11 <= s <= 14. Write

    d = Ku,   V = d'd,   W = V - 4s^2/23,   C = tr(K^3).

For m >= 25, use 14 sqrt(2m) <= 2m + 49 in the first shifted
exponent. The loss is at least 7m/(350+4m) >= 381/1000.
Henceforth m <= 24, so t <= 6.

### Two contributions to the loss

In the log integral above, average over both v and the eigenvalues,
using weights proportional to x^2 and density 2v. The weighted mean
of x is C/(12m), since the sums of cubes and squares are C/216 and
m/18. Jensen now gives

    log(24^23 / det H) >= m^2 / (36m + 2C).

The denominator is positive since every x > -1. To retain the cost
of irregular degrees in the inverse estimate, put A = (T+529)/23
and z = Hu - Au. Expanding the quadratic form gives

    u'H^(-1)u = 23/A + z'H^(-1)z / A^2,
    z'z = 16W,    lambda_max(H) <= 24 + 4 sqrt(2m) <= 52.

Since det G = det H (1 - u'H^(-1)u), the correction factor is at most

    T/(T+529) * (1 - 8464 W / (52 T (T+529)))
      <= T/(T+529) * exp(-W/560),

using T <= 135. Thus the two losses add in the exponent.

### Charging signed triangles

For the three edge entries a,b,c of a vertex triple let p,q,r be
their respective penalties. Each entry lies in [-3,4] since the
penalties sum to at most six. The finite lemma triangle_charge gives

    6abc <= 2(ab+bc+ca) + 2(p+q+r) + 6(pq+qr+rp).

Summing over unordered triples gives C on the left. The cross terms
sum to V - 2m by expanding each squared degree. Each edge occurs 21
times. Each pair of distinct incident edges occurs once, so the sum
of penalty products is at most t(t-1)/2 by integrality. Consequently

    36m + 2C <= B(V) = 32m + 2V + 84t + 6t(t-1).

Since d_i^2 >= max(d_i, 3d_i-2) for integral degrees, degree_bounds
gives V >= v = max(2s,6s-46). In particular B(v) >= 36m.
The loss lower bound

    F(V) = m^2/B(V) + (V - 4s^2/23)/560

is increasing on this interval. Its derivative is at least
1/560 - 2/36^2 > 0. This is why one can use a minimum degree
square sum even though the triangle bound grows with V.

### Exact cutoffs

For s = 11,12,13,14 respectively, small_mass checks F(v) >= x for
x = 0.290, 0.290, 0.350, 0.381. All four minima over feasible
penalty ranges in this relaxation occur at t = 0. At s = 14 the
minimum is 64291/168728. With P4 the degree-four exponential Taylor
polynomial, a record improvement would require

    D^2 (T+529) P4(x) < 24^23 T.

The theorem moment_min rules this out, yielding T >= 143. The Lean
results in MomentLoss.lean cover the finite and integer inequalities.
The spectral estimates, summation over triples and combination of
the bounds are paper arguments. The conclusion is necessary only.
At s = 15, t = 0 the same relaxation permits the balanced degree
profile, so extending the cutoff needs further information.

## A two-moment upper budget and 91 penalty cutoffs

Together with s >= 15 above, the new bounds give

    15 <= s <= 105,    143 <= T <= 863,    s + 4t <= 105,    t <= 14.

At t = 14 only 33 <= s <= 48 remains. This argument needs no
historical budget. It uses the first two spectral moments of a family
of shifts, including the original Gram matrix.

### Extremal product with fixed variance

For 23 positive eigenvalues of mean b, let R be the sum of squared
deviations from b and put y = sqrt(22 R / 23). Every eigenvalue is
at most b+y by Cauchy on the other 22 deviations. Also y < 22b,
since the sum of squares is strictly less than the squared sum.
Then

    product <= (b+y) (b-y/22)^22.

For R > 0 put l = b-y/22 and h = b+y. Interpolate log by the
quadratic matching value and derivative at l and value at h.
The interpolation error (log minus quadratic) at any positive
eigenvalue z distinct from the nodes is

    (z-l)^2 (z-h) / (3 xi^3) <= 0

for some positive xi, by applying Rolle's theorem three times to the
error minus a multiple of the nodal cubic vanishing at z. The sum of
the quadratic depends only on the first two moments, which agree
with those of one h and 22 copies of l. This proves the bound, with
R = 0 immediate. The log of the bound has derivative
1/(b+y) - 1/(b-y/22) <= 0 in y, so rounding y DOWN is safe.

### Integer witnesses

Take a = i/20 for 0 <= i <= 20. For G+aJ the mean is b = 23+a.
Squaring its off-diagonal entries gives

    R = 506(a-1)^2 + 16(a+1)s + 64t.

As before det(G+aJ) > D^2 (T+529a)/T. In SpectralBudget.lean,
variance is 400 R. With B = 200000 b and any natural x satisfying
23 x^2 <= 22 (400 R) 10000^2 and x < 22 B, improvement requires

    (B+x) (22B-x)^22 (20T) > D^2 (20T+529i) 200000^23 22^22.

This is the hypothesis Survives. At i = 0 the T factors cancel,
and x = 9178803 already contradicts the test for s+4t >= 106.
For each remaining s, the Python scan finds the first penalty k
excluded by one grid shift using floor(200000 y). The same witness
works for every larger penalty since R increases and T stays fixed.
Even i = 5 alone excludes t = 15 for 15 <= s <= 45.

The table stores (k,i,x) in increasing s order starting at 15.
Lean checks the witnesses independently of the search, proves the
budget and per-row exclusions, and checks that the cutoffs sum to
869. These are candidate pairs for this filter only. No existence
or optimality claim follows. The interpolation and matrix arguments
remain on paper. Run python -B tests/spectral_budget.py --lean to
print the table declaration. The default run checks it against the file.

## Excluding T = 143 by counting induced paths

Together the preceding estimates and the exact search below give **s >= 16,
T >= 151** for a record improvement. This removes the five pairs at s = 15
from the spectral envelope, leaving 864 pairs before further tests.

At s = 15 the spectral table gives t <= 4, hence m <= 23. Repeat the
third-moment argument with T = 143. Use r = 591 in the loss W/r since
52 * 143 * 672 <= 591 * 8464. For t = 0 use r = 523 instead, since
24 + 4 sqrt(30) <= 46 and 46 * 143 * 672 <= 523 * 8464.
The fourth Taylor polynomial at 0.426 already rules out improvement,
so W/r < 0.426 and 44 <= V <= 290.

### Saving charges at small variance

If t <= 2 and V < 68, each degree satisfies

    (d-1)(d-2) <= sum_i (d_i-1)(d_i-2) = V - 44 < 24.

Thus d <= 6. Entries belong to {-1,0,1,2}, and each negative
edge adds two to the difference between support size and degree.
For an exceptional edge ij, at most three negative incidences occur
at its endpoints since only ij can count twice. Also d_i+d_j <= 10
since two degrees at least five would cost at least 12+12. Thus the
two support sizes sum to at most 16. Removing the endpoints leaves
at most 14 third vertices adjacent to either endpoint.

In the triangle inequality omit the linear penalty of an edge when
both other entries vanish. This is valid since the two sides then
vanish. Each penalty now contributes at most 14 times instead of 21,
so replace 84t by 56t in B(V) in this range. The product term stays
unchanged. Testing m^2/B(V) + W/r < 0.426 leaves only t = 0, V <= 76.

Now let P count unordered induced three-vertex paths. Each triangle
closes three wedges, so C = V - 30 - 2P. Subtracting 4 min(P,8)
from B(V) therefore still gives an upper bound on 36m + 2C.
The same test forces P <= 7, and V = 2P mod 6 gives V <= 68 when
P > 0. Boundary.lean checks the local charge, endpoint arithmetic,
Taylor cutoff, finite implications and final nonsquare. The matrix
bounds and counting identities are on paper. The enumeration is Python.

### Exhausting the components

A connected nonclique contains an induced three-vertex path. Start
there and add vertices in connected order, trying every nonempty
neighborhood in the current component. Each addition creates a path.
For a proper neighborhood take a crossing edge by connectivity, and
for a universal vertex take an old nonedge. Hence nine vertices suffice.
Count new paths by adding missing edges within the neighborhood and
edges crossing its boundary. For a partial graph with e edges and
squared degree sum v, v + 30 - 2e bounds the final V from below since
adding an edge increases v by at least two. This justifies pruning
noncliques above 68. Cliques have size at most six by the edge budget.

For each completed component retain size, e, v, P and the two integers
A = det M, B = A u'M^(-1)u for M = 6I+K on that component. M is
positive definite since the Frobenius norm of K is at most sqrt(30).
Compute -B as the determinant bordered by ones with zero corner.
Combine signatures with repetition in sorted order, adding the first
four statistics and multiplying pairs by (A,B)(a,b) = (Aa,Ba+Ab).
Equal signatures are interchangeable for all these tests.

At size 23 and 15 edges, det G = 2^44 (4A-B). The 111 component
signatures give 226 distinct surviving triples (V,P,4A-B). Only
(44,1,440080790625000000) beats the threshold. Its last entry lies
strictly between the squares of 663385853 and 663385854, impossible
for an integral sign factor. This search includes P = 0 independently
of the general clique obstruction below.

## Excluding T = 151

At s = 16 the spectral table gives t <= 5. We can remove all five
positive penalties, leaving 859 pairs in the envelope after the
T = 143 exclusion. For the remaining simple graphs with 16 edges
there are at most 13 induced three-vertex paths.

Write V for the degree square sum as before. Since the degrees sum
to 32, V is even and the sum of (d-1)(d-2) is V-50. For endpoints
of any exceptional edge the inequality (d-4)^2 >= 0 gives

    5(d_i+d_j)-28 <= V-50.

An incident entry a adds [a != 0]-a to support size minus degree.
This is at most twice its penalty, and also at most its penalty plus
one. Apply the second estimate to both copies of the distinguished
edge and the first to all other incident edges. Removing the two
endpoints saves two, so the number of third vertices touching either
endpoint is at most

    h = min(21, floor((V-22)/5) + 2t).

Use the sparse triangle charge from T = 143, now checked on [-2,3]
for total penalty at most five. Each linear penalty is charged at
most h times. Moreover C is six times the sum of unordered triangle
products, even for signed entries. Thus for m = 16+2t we can use

    B = 12 floor((32m + 2V + 4ht + 6t(t-1))/12).

Use r = 583 for t <= 1 and 656 otherwise. Indeed sqrt(2m) is at
most 6 and 29/4 respectively, giving (24+4 sqrt(2m)) 151 * 680
<= 8464r. The sixth Taylor polynomial at x = 937/2000 exceeds
24^23 * 151 / (680 D^2). Hence improvement requires

    m^2/B + (V-1024/23)/r < x.

The second term forces V <= 352. Order151.lean checks the local
inequalities, rounding, cutoff and finite implication t = 0, V <= 116.
For t = 0 subtract 4 min(P,14) inside the rounding numerator, since
C = V-32-2P. The same test excludes P >= 14. The matrix estimates
and summation over triples remain paper arguments.

The independent order151.py sieve enumerates integer triangle counts
at zero penalty. It leaves 109 (V,P) pairs before graph realizability
or determinant checks. Only 103 pairs occur in the component search.

### From path profiles to determinant certificates

The component enumeration in tests/components151.py gives **s >= 17,
T >= 159** for a record improvement, leaving 858 pairs in the envelope.
It uses the same connected growth and determinant signatures as at
T = 143. Here sqrt(32) < 6 still ensures positive definiteness of
6I+K. The path budget allows noncliques on up to 15 vertices.

For each added vertex let d be its degree, S the sum of the old
degrees of its neighbors and I the number of edges among them.
Then V increases by d^2+d+2S. The new paths number
binom(d,2)-I with the vertex in the middle and S-2I with it at an
end. For the current path count p, cap V by the largest allowed V
at any path count at least p. While growing a component, reserve two
units of V per missing edge. Once a component is closed, all remaining
edges lie on unused vertices. If there are n such vertices and e
edges to place, write 2e = nq+r with 0 <= r < n. Summing
(d-q)(d-q-1) >= 0 gives the stronger reserve

    V_remaining >= (2q+1) 2e - nq(q+1) = nq^2 + r(2q+1).

With no vertices left, require e = 0. The stronger reserve can reject
a completed component while still allowing it to grow.

To remove duplicate growth histories, partition vertices by counts
of neighbors in each current cell until stable. In a cell whose
vertices are not all interchangeable, try each vertex as a singleton
and refine again. Within a cell of twins every transposition preserves
adjacency, so any order suffices there. Keep the least resulting
adjacency tuple. Every tuple is a relabeling, and all neighborhoods
are tried on the retained representative. Thus merging equal tuples
cannot lose an extension.

The 3,069 component signatures yield 28,539 distinct (V,P,4A-B)
triples after filling unused vertices with isolates. Exactly 52 scores
exceed 662671875^2. Each lies strictly between consecutive squares.
Since det G = 2^44 (4A-B) must itself be a square, none can improve
the record. Components151.lean proves the summed reserve inequality
and checks all 52 integer brackets. Python checks that the list agrees
with the search and reproduces the 226 triples by count and sole
above-record triple at T = 143. Completeness of the search relies on
the argument above and the Python implementation.

## A structural obstruction at zero penalty

If t = 0, any record improvement must contain an induced three-vertex
path in K. Indeed a graph with no such path is a disjoint union of
cliques (take a shortest path between nonadjacent connected vertices).
The following exact sieve excludes every such union, including isolated
vertices. It is independent of the spectral cutoffs.

For block sizes j summing to 23, H is block diagonal with blocks
4(5I + J_j), and G = H - J. Define

    A = product 5^(j-1)(5+j),    B = A sum j/(5+j).

The determinant lemma gives det G = 2^44 (4A-B). Appending a block
multiplies A by 5^(j-1)(5+j) and replaces B by
5^(j-1)((5+j)B+jA), using the old A. Since det G is a square,
4A-B must be a square above 662671875^2. Of all 1255 nonincreasing
partitions, 16 pass. The recursion in tests/cliques.py chooses the
first part and caps the next part at that value, so each appears once.

### Testing one column at a time

Let y be any column of a putative sign factor X with XX' = G.
Invertibility implies X'G^(-1)X = I. Write z_j for the sum of y in
each block, indexing repeated sizes separately. Set

    L = lcm of the (5+j),   w_j = L/(5+j),   delta = 4L - sum j w_j.

Each inverse block of H is (I - J_j/(5+j))/20. Thus

    y'H^(-1)y = (23 - sum w_j z_j^2/L)/20,
    y'H^(-1)u = sum w_j z_j/(4L),    1-u'H^(-1)u = delta/(4L).

Here delta is positive by the determinant test. Substituting into
the rank-one inverse formula for y'G^(-1)y = 1 gives

    delta (sum w_j z_j^2 - 3L) = 5 (sum w_j z_j)^2.

Enumerate each z_j from -j to j in steps of two. Negating a column
preserves G and lets us choose its odd total congruent to 3 mod 4.
Sorting sums within equal sizes preserves every statistic used below.

### Forced totals across the 23 columns

A size-j block sum vector has squared norm j(20+3j) by summing its
Gram block. Two different size-j blocks have inner product -j^2.
For n blocks of this size the two column statistics and totals are

    sum z_i^2                  n j(20+3j)
    sum_{i<k} (z_i-z_k)^2      n(n-1) j(20+4j).

Reject an empty profile set or any total outside 23 times the range
of its statistic. Only (9,5,5,2,2) remains, with eight profiles.
Writing their entries as (a,b,c,d,e), every (b+c)(d+e) is nonnegative.
Yet its sum across columns equals the sum of the 10 by 4 cross block
of G, which is -40. This excludes the last partition.

CliqueColumns.lean verifies this final obstruction independently.
With L = 70 and delta = 125 it checks all 3240 choices of positive
entry counts without sorting or normalizing signs, then proves the
contradiction for any list of valid columns. The matrix identities
are paper arguments and the partition and moment sieve is Python.

## One pair of overlapping cliques

At t = 0 we can also exclude a component consisting of two cliques
with nonempty intersection and nonempty exclusive parts, provided all
other components are cliques. In particular a record improvement needs
at least two induced three-vertex paths. If there were exactly one,
any outside vertex adjacent to the centre would either extend a path
through a missing leaf or form another path with both leaves. A vertex
adjacent to a leaf alone or to both leaves but missing the centre also
creates another path. Thus the unique path would be an entire component.

Write a <= b for the exclusive sizes, c for the intersection size and
tail for the remaining clique partition. Set M = H/4 and let p consist
of a,b followed by tail. Use A,B from the previous section on p alone.
Eliminating p from M leaves the Schur complement 5I + (r/d)J on c, where

    d = (5+a)(5+b),    r = 25-ab,    h = 5d+cr.

Indeed the two exclusive blocks subtract a/(5+a) + b/(5+b) from
the coefficient of J. Positive definiteness requires h > 0. For the
all-ones vector the residual after elimination is constant r/d, so

    det M = A 5^(c-1) h/d,
    D = 4 - u'M^(-1)u = 4 - B/A - c r^2/(dh),
    det G / 2^44 = D det M.

Enumerating positive sizes and all tails in tests/overlap.py gives
35 squares above the record threshold. For a sign column y let x_i
denote the sums on p and z the intersection sum. Write

    U = sum x_i/(5+p_i),    Q = sum x_i^2/(5+p_i),
    V = x_1/(5+a) + x_2/(5+b),    W = z-cV.

The residual on the intersection is y restricted there minus V times
the ones vector. Applying the inverse Schur complement gives

    u'M^(-1)y = U + rW/h,
    5 y'M^(-1)y = 23 - Q - 2zV + cV^2 - rW^2/h.

Thus the column test is

    D (Q - 3 + 2zV - cV^2 + rW^2/h) = 5 (U + rW/h)^2.

The script scales U,Q,V,W by L = lcm(5+p_i) and D by hL.
Only equal-sized tail blocks can be freely sorted in this enumeration.
For each square candidate it also constructs G directly and checks
its determinant and the vanishing determinant of G bordered by y
and a corner 1 for each accepted profile.

Group tail blocks by size, keeping each exceptional part separate.
Check the range of each product of group sums, including squares,
alongside the earlier tail moments. For a group of m rows in blocks
of size j the square total is 20m + 4mj - m^2. Distinct groups of
sizes m,n have product total -mn except between the intersection
and either exclusive part, where it is 3mn. Two cases survive.

* (1,1,1) with four tail blocks of size 5 has nine profiles.
  When the leaves agree, flip both to +1 by negating the entire column
  if necessary. Let z be the centre sign and S,F the sum and sum of
  squares of the four tail sums. Substitution gives

      900(108-24z) + (100+40z+34S)^2 = 3672F.

  PathColumns.lean checks the relaxed ranges S even in [-20,20]
  and F congruent to 4 mod 8 in [4,100], proving F >= 92.
  Hence F >= 46(1 + leaf product) even for disagreeing leaves.
  Lean sums this inequality to obtain 700 >= 46(23-1), impossible.
  The translation from the matrix to these scalar hypotheses is on paper.
* (1,5,4) with tail (5,5,2,1) has thirteen profiles. Writing the
  tail sums as u,v,t,w, each satisfies (u+v)(t+2w) >= 0.
  Summing over columns gives -10(2+2) = -40, a contradiction.
  OverlapColumns.lean proves this second separation and contradiction
  from the scalar column equation and two cross moments. The preceding
  sieves and the passage from matrices to scalar data remain outside Lean.

### A direct check for the asymmetric overlap

Negate each column if needed to set w = 1. Both the bordered determinant
and every pair product are invariant. In order (x,y,z,a,b,t,1), where
a,b now denote the two size-five tail sums, the block sizes are
(1,5,4,5,5,2,1). The parameters above give L = 210, h = 380, r = 20
and hLD = 144500. With lower-case letters for scaled quantities, set

    v = 35x + 21y,   u = v + 21(a+b) + 30t + 35,
    q = 70 + 21(y²+a²+b²) + 30t²,   W' = 210z - 4v.

Here the constant 70 uses both singleton squares. Clearing denominators
in the column test gives the residual in OverlapColumns.lean. Its inputs
use the number of positive signs in each block. No sorting or total-sum
congruence is needed. Only a+b < 0 and t in {0,2} can violate separation.
There are 15 ordered pairs with negative sum, hence 15·2·2·6·5 = 1800
potential violations. Kernel reduction excludes every one. Summing uses
the two moments of (a+b)t and (a+b)w separately, equal to -20 and -10
because all corresponding cross entries are -1.

The Python audit checks proportionality with a nonzero common factor
between the residual and the 24 by 24 bordered determinant on all 6480
inputs. Within-block permutations preserve G, so one representative per
input suffices. Restoring the original sign convention and sorting the
two equal tail blocks recovers exactly the thirteen profiles.

## Three or more cliques sharing a hub

Take K to be the adjacency matrix of cliques meeting only at one
common vertex, together with arbitrary disjoint cliques. Let p list
the petal sizes excluding the hub, and t the disjoint sizes. Both are
partitions, with |p| + |t| = 22 by weight and at least three petals.

Write B = (G+J)/4. For the nonhub blocks 5I+J of p, let A be their
product determinant and b/A the sum of all entries of their inverse.
Define C,d analogously for t. A block of size j contributes determinant
(5+j)5^(j-1) and inverse sum j/(5+j). Eliminating the petals leaves
hub pivot H/A where H = 6A-b. The inverse sum on the hub component is

    b/A + (1-b/A)^2 A/H = (A+4b)/H.

Thus det(G)/4^22 = (4H-A-4b)C-Hd by the determinant lemma.
Of 38,243 partition pairs, 6,034 beat the squared threshold and 25
give squares. For each square windmill.py checks the full determinant
and tests each accepted profile and one rejected profile by bordering.

Normalize the hub sign to +1. Temporarily use rational weights 1/(5+j).
Let P,T be weighted size sums on p,t, v,u the weighted column block
sums on p and on both lists respectively, and q the weighted sum of
squared block sums. Put h=6-P, r=1-P, w=1-v and D=h(4-P-T)-r^2.
For column z, block elimination gives

    z' B^-1 z = (22-q)/5 + w^2/h,
    one' B^-1 z = u + rw/h,    4 - one' B^-1 one = D/h.

Substitute in z' G^-1 z = 1 to obtain

    D [h(q-2) - 5w^2] = 5(hu+rw)^2.

The script scales each linear quantity by the common denominator
and D by its square. Equal blocks can be sorted separately on each
side since all tested moments are invariant under these permutations.

Only p=t=(5,5,1) passes individual moment ranges, with twelve profiles.
Write (a,b,e) and (c,d,f) for the two triples of sums. Scaling by 30
gives h=145, r=-5 and D=7225. Windmill.lean proves from this scalar
equation that (1+e)(c+d) >= 0. For e=-1 this is immediate. For e=1
the kernel excludes all negative c+d without sorting. Yet the hub and
the singleton petal each have inner product -1 with each of the ten
rows in the two disjoint size-five blocks. The required total is -20.
Lean proves the contradiction given these moments. The matrix reduction
and the preceding enumeration remain outside Lean.

## A shared clique of arbitrary size

Replace the windmill hub by a clique of k rows, each adjacent to
every petal row. Keep at least three nonempty petals and allow a
disjoint tail. The new scan covers 2 <= k <= 20. Together with the
single hub and two-petal calculations this covers all common-core
clique families of this form.

Use the rational weights and P,T,v,u,q from the windmill calculation.
Write z for the hub sum and retain r=1-P. Eliminating the petals and
tail in B=(G+J)/4 leaves 5I+rJ on the hub. Its eigenvalues are 5 on
contrasts and h=5+kr on constants. Put D=h(4-P-T)-kr^2. The removed
blocks have determinants A,C and weighted numerators b=AP,d=CT.
The determinant lemma gives

    det(G)/4^22 = 5^(k-1) A C D
                = 5^(k-1) [(4H-kA-(5-k)b)C-Hd],  H=Ah.

Indeed the all-ones vector reduces to r times the hub ones vector.
A sign column s reduces to its hub entries minus v, with sum W=z-kv.
Using the inverse (I-rJ/h)/5 on that residual gives

    5 s' B^-1 s = 23-q-2zv+kv^2-rW^2/h,
    one' B^-1 s = u+rW/h.

Thus the necessary equation s' G^-1 s = 1 becomes

    D [h(q-3)+10zv-5kv^2+rz^2] = 5(hu+rW)^2.

Both sides scale by L^4 after clearing denominators as in sunflower.py.
Column negation permits z >= 0. At zero the scan keeps both orientations.
The 83,243 partition pairs give 3,871 above threshold and 30 squares.
All 30 determinants are checked directly, as are bordered determinants
for every root and a nonroot when available at each hub sum.

For each side group equal-sized blocks together, keeping the hub
separate. For groups U,V the sum over columns of their two group sums
multiplied together equals the sum of G on U times V (Cartesian product).
One candidate has no roots. Of the 29 with roots (123 profiles in all),
28 violate an individual product range.

The exception has k=3, p=(1,1,1), t=(10,1,1,1,1,1,1,1).
Let x,y sum the three petals and seven isolated rows respectively.
Within either group distinct rows have inner product -1, so their
squared sums total m(24-m) for group size m. This requires 63+119=182.
But each column has x^2+y^2 >= 10, giving at least 230. Sunflower.lean
checks this implication by kernel reduction with L=30, scaled h=195
and scaled D=9075, then proves the list contradiction. Python checks
agreement of the two residuals on all exceptional profiles. The theorem
impossibleFromRows now derives both totals from the individual row
inner products. For a group of size m, adjoining another row adds
23 - 2m to the energy. The column index is independent of the profile,
so repeated profiles need not encode identical columns.

### Eliminating mixed products from the sunflower test

For each class of equal-sized blocks on one side, let S be its column
sum. With m rows and block sizes j, its required total of S^2 is

    m(24-m) + 4 sum_j j(j-1).

The correction counts ordered pairs within blocks. The scan checks
this formula against direct Gram sums. Of the 29 nonempty supports,
26 fail a single square range and two more fail a sum of two squares.
The remaining support has k=3, four singleton petals and tail
(8,4,1,1,1,1). Write z for the hub sum and b for the four-clique sum.
All seven profiles have z^2 + 2b^2 in {9,41}. If N columns give 41,
then 207 + 32N = 87 + 2(128) = 343, forcing N = 17/4.
Thus class squares alone suffice for this entire scan, including
a congruence in the last case.

For this tail let x and y denote the two sums over singleton rows
(petals and isolated rows respectively), and a the eight-clique sum.
With L = lcm(6,13,9) = 234, the scaled residual is

    78^2 residual / L^4 = 363 Q - 5 (65x + 78y + 36a + 52b + 26z)^2
    Q = 72a^2 + 104b^2 - 1560 + 260zx - 65x^2 + 52z^2.

Indeed h/L = 6, delta/L^2 = 121/13 and loss/L^2 = Q/156.
The Python check compares both sides on all 2,250 profiles, including
nonroots. Lean checks the modular implication directly on that domain.
For m distinct rows with constant off-diagonal inner product d, expanding
the squared sum gives 23m + m(m-1)d. Taking d = 3 yields the hub and
four-clique totals above, while d = -1 covers the earlier independent
groups. Modular.impossibleFromRows combines these identities with the
finite check. It still assumes normalized profiles satisfying the reduced
equation and matching the hub and four-clique row sums. The reduction
from the matrix and the general scan remain outside Lean.

## Several disjoint sunflower components

For order 23 the exact scan excludes every record improvement where
the graph of 3 entries is a disjoint union of cliques and at least two
sunflowers, with all other off-diagonal entries equal to -1. Here each
sunflower has a nonempty clique hub joined to at least two nonempty
mutually disconnected petal cliques. This includes two-petal overlaps
and singleton hubs in any combination. The hub is recovered as the
universal vertices in its component. Removing it recovers the petal
partition. Sorting components by size and then by these data gives one
representative per graph. Each uses at least three rows, so seven hubs
suffice. The remaining rows have an arbitrary clique partition.

For each block of B = (G+J)/4 keep the pair (a,b) of determinant and
all-ones adjugate sum. Direct sum multiplies pairs by

    (a,b)(c,d) = (ac, bc+ad).

This follows by adding the inverse quadratic forms b/a and d/c.
Starting with the petal pair (A,b), the hub calculation above gives

    a' = 5^(k-1) [5A + k(A-b)]
    b' = 5^(k-1) [kA + (5-k)b].

Indeed b'/a' = P + kr^2/h with P=b/A. Skip h <= 0 since B must be
positive definite. For the combined pair (a,b), S = 4a-b equals
det(G)/4^22. Test S against the record squared after scaling and
require a perfect square.

For a column, accumulate two numbers from each component using the
single-hub notation, treating the clique tail as k=z=0.

    X = sum (q + 2zv - kv^2 + rW^2/h)
    Y = sum (v + rW/h)

Then 5 s' B^-1 s = 23-X and one' B^-1 s = Y. Applying the rank-one
inverse formula to G gives the necessary column equation

    S (X-3) = 5a Y^2.

The script clears denominators before enumerating products. Negating
the whole column allows a nonnegative first hub sum. Sort equal-sized
petal sums within each component independently, and likewise within
the tail. This preserves X, Y and every statistic used below.

Group rows by hub and by petal size separately in each component,
and by clique size in the tail. For groups U,V let f be the product
of their column sums. Its total is the sum of G over U times V.
First check whether this total lies between 23 min f and 23 max f
on the roots. For survivors form one equation per group pair plus
the constant statistic 1 with total 23. Columns of this system index
root profiles and unknowns are multiplicities. Elimination modulo 101
produces a linear combination vanishing on every profile with nonzero
required total. Recomputing that combination on the original equations
checks the witness independently of the elimination steps.

    hubs    scanned    above    no roots    interval    mod 101
       2     991529   113700          18          73          8
       3    1018586   205039          20          46          6
       4     238301   117261           4           8          1
       5      18703    13075           1           0          0
       6        746      520           0           0          0
       7         18        9           0           0          0

The last three columns partition the 185 above-record squares.
tests/forest.py checks all 185 determinants directly and checks a
bordered determinant for every root and the first profile per matrix.
Forest.gram_valid proves the mixed totals from row dot products.
Forest.obstruction proves the modular certificate implication for
arbitrary valid statistics. The graph enumeration, inverse reduction
and individual certificate checks remain outside Lean.

## One path of cliques with arbitrary disjoint cliques

For binary K, replace the vertices of a path of length at least three
by nonempty cliques, joining consecutive cliques completely. Allow any
partition of the remaining vertices into isolated cliques. This family
contains an induced four-vertex path and so escapes the sunflower scan.
The exact computation in tests/path_blocks.py excludes this entire
family above D, without using the coupled budget.

Write B = (G+J)/4. On the path, B acts by 5 on within-block contrasts.
On normalized block indicators its matrix A has diagonal 5+m for a
block of size m and off-diagonal sqrt(lm) for consecutive sizes l,m.
The all-ones vector has coordinates w_i = sqrt(m_i). For a prefix store
d = det A, prev = the preceding determinant, b = d w' A^(-1) w and
e = d (1 - sqrt(l) (A^(-1) w)_last). Start with (1,0,0,1) and l=0.
Appending m gives

    h = (5+m)d - lm prev
    d_new = h,   prev_new = d
    b_new = (bh + m e^2)/d,   e_new = h - m e.

Indeed the last inverse diagonal is prev/d by cofactors. The new
Schur pivot is h/d and the residual right hand side is sqrt(m)e/d.
This gives both the quadratic increment and the new last solution
coordinate sqrt(m)e/h. Stop at h <= 0 since h is affine in m with
positive intercept and B must be positive definite. Reversal preserves
the graph, so keep only the lexicographically smaller orientation or
a palindrome. For tail pair (c,f) as in windmill.py and r path contrast
dimensions, the determinant lemma gives

    det G / 4^22 = 5^r ((4d-b)c - df).

Of 7,253,021 configurations passing shifted positivity, 2,033,648
exceed the squared threshold and 167 of these are squares. The script
rechecks each square on the full G. For a column x of an invertible
sign factor X with G = XX', X' G^(-1) X = I implies
x' adj(G) x = det G. With L = det G, the matrix 20 adj(G) - L I
annihilates every within-block contrast and is symmetric. Its entries
are thus constant on block rectangles, checked explicitly in the scan.
Writing Q for these constants and z for block sums gives

    3L + z' Q z = 0.

Sorting equal-sized tail blocks and flipping the column to make the
first path sum nonnegative preserve this equation and all tested
moments. The scan checks a full bordered determinant for each root.
There are 33 cases without roots. For 112 more, some mixed total lies
outside 23 times the range over roots. The remaining 22 give modular
obstructions as in the forest scan. Forest.rectangle and
Forest.profile_equation prove the compression given the adjugate
decomposition and column identity. Forest.interval proves the range
test. The matrix identities, enumeration and concrete witnesses remain
outside Lean.

## Exact separation by pairs of moments

The 15 forest and 22 path candidates reaching modular elimination
also admit a geometric test. For each pair of mixed moments (including
squares), project each admissible column to its two products z and
let T be the pair of forced Gram totals. A factor would give 23 such
points summing to T. Thus a linear functional positive on every
23z - T excludes even nonnegative real profile weights of mass 23.

The search in tests/separation.py is complete for this two-coordinate
test. Neither coordinate alone separates, by the preceding interval
checks. Normalize the first coefficient to a = 1 or -1. A gap (x,y)
requires b > -ax/y for y positive, b < -ax/y for y negative, and
ax > 0 for y zero. The extremal bounds are compared by integer cross
products. When the open interval is nonempty, take the mediant of
its reduced endpoints and clear denominators. Equality of endpoints
fails the strict test, including when the target lies on a hull edge.

| Family | After single moments | Strict pair cut | No pair cut |
| --- | ---: | ---: | ---: |
| Forest | 15 | 10 | 5 |
| Path | 22 | 19 | 3 |

The eight remaining targets lie in every tested planar convex hull by
finite-dimensional separation. This does not imply a common set of
weights across projections. The original modular checks still run on
all 37 cases.

Forest.planes_checked verifies all 29 cuts on the supplied supports.
Plane.exclude derives the contradiction from support membership,
length and the two moment totals, which gram_valid supplies for row
groups. Comments index the lower triangle in scan order starting at
one. Python regenerates the table from the full scans and checks it
against Lean. Completeness of the profile lists, the correspondence
of the projected data to each Gram matrix and the negative search
results remain computational.

## Closing the eight remaining convex hull tests

All 37 targets fail the joint real-weight relaxation. The 29 pair cuts
above and five triple cuts leave just three cases requiring a wider
certificate in this search.

| Family | Minimum support 2 | Minimum support 3 | Lower bound 4 |
| --- | ---: | ---: | ---: |
| Forest | 10 | 4 | 1 |
| Path | 19 | 1 | 2 |

Support here counts nonzero moment coefficients. For a triple of
centered entries (x,y,z) from 23 times a profile minus its target,
seek a*x + b*y + c*z > 0 simultaneously for every profile. Since
pairs failed, normalize a to either sign of one. For z positive and
another point (u,v,w) with w negative, compatibility of the lower
and upper bounds on c requires

    a*(z*u - w*x) + b*(z*v - w*y) > 0.

Together with constraints at z = 0 these are sufficient, since every
lower endpoint then lies strictly below every upper endpoint. Solve
for b by rational interval intersection, back-substitute for c and
clear denominators. The search exhausts all triples before declaring
failure. A zero coefficient would contradict the preceding pair scan.

For the remaining forest and two path cases, integer elimination on
the original moments including the mass row produces weights on
20, 17 and 32 moments respectively. These sizes are upper bounds.
Removing the mass term gives a functional constant at K on every
profile, with target value strictly below 23*K after choosing sign.
Thus even signed real weights of mass 23 fail in these three cases.

Forest.residual_checked checks the strict inequalities in the Lean
kernel. Forest.exclude_residual uses the coordinate sums and membership
of each of 23 columns in the supplied support. The real-weight
interpretation follows on paper by summing the inequalities with
nonnegative weights of total mass 23. Python regenerates the supports
and checks the affine equalities and search counts. As for the pair
cuts, Lean does not certify the scan or profile enumeration.

### Deriving the eight residual targets from the Gram graphs

For each of the five forests and three paths, number the rows from 0
through 22 in the order used by the profile search. Store the neighbors
of each row in the graph of off-diagonal entries equal to 3. Then
G = 24I - J + 4A. For a rectangle U x V its forced total is

    24 |U intersect V| - |U| |V| + 4 sum_{i in U} |N(i) intersect V|.

This counts both orientations of internal edges, including when U = V.
The generator tests/layouts.py builds each flower as a union of cliques
on the hub and one petal, and each path from consecutive block unions.
It decodes the one-based moment indices in lower triangular order
(the mass equation has index zero) and checks the formula above.

In Lean, layouts_checked instead sums the entries of each rectangle
directly. The length check prevents zip from dropping cases.
project_totals lifts gram_valid to a whole projection by induction.
Consequently exclude_gram needs only the Gram equations, column count
and projected support membership for the selected case. No moment
totals are assumed. This works for arbitrary integer entries whenever
the support condition holds. The correspondence of the stored graphs
to the search and the completeness of the supports remain Python checks.

### Rational mixtures and quantitative separation

For each residual cut with weights w and target t, define
g(z) = 23 w.z - w.t. In residual order the exact extrema are

    case    min g    max g
       1       92    54924
       2     8556   325128
       3    22218   479274
       4      184   211784
       5   127600   127600
       6     1058    79074
       7     1248     1248
       8   932312   932312

For rational masses m_i/d with d positive, the equations force
sum m_i = 23d and sum m_i z_i = d t. Hence sum m_i g(z_i) = 0.
Nonnegative numerators give a lower bound of 23d times the minimum.
In cases 5, 7 and 8 this is an equality even for signed numerators.
Forest.exclude_mixture proves the contradiction for any finite list
of supported points, with repetitions allowed. Forest.ranges_checked
certifies the bounds and tests/triples.py checks attainment.

The gaps also quantify sensitivity to errors in the target. If a
nonnegative mixture of mass 23 realizes t + e, summing the gaps
with those masses gives 23 w.e, so w.e must be at least min g.
For the three constant cases w.e must equal min g even with signed
masses. Compare errors using the stored weights, since rescaling
a cut also rescales its gap. This perturbation argument and the
extension to real masses are on paper. All conclusions assume the
same projected support, which may change if the Gram graph changes.

### Exact cost of relaxing the 29 planar supports

Allow each of 23 columns to be any sign vector. Charge one unit
when its projected pair lies outside the listed support, and keep
only the two prescribed totals. In planes order the minimum costs are

    forest   1 6 7 3 4 8 2 2 2 1
    path     2 2 2 5 2 2 2 1 1 3 1 1 2 2 4 2 3 4 1

For example, even allowing seven arbitrary exceptions cannot repair
the sixth forest projection. Eight suffice for these two equations.
This gives no construction satisfying the other Gram equations.

To generate the ambient pairs, assign each involved group of size n
a sum from -n to n in steps of two. Distinct groups are disjoint,
so all assignments are realizable. Reuse each sum in both products,
including repeated factors. tests/defects.py also rebuilds the target
from the graph. It searches integer linear scores perpendicular to
differences within either point set, plus the coordinate directions.

Let g and h be lower bounds for the score on supported and ambient
pairs respectively, with g > h. For d exceptions the target score
is at least 23g + (h-g)d. A strict upper bound of 23g + (h-g)(k-1)
therefore forces d >= k. Forest.budgets_checked checks the tables
and Forest.defect_bound proves this implication for arbitrary lists
with the prescribed length, totals and ambient membership.

For sharpness the Python calculation starts at (0,0) with cost zero.
Each step adds one ambient pair and its charge, retaining the least
cost at each sum. Equal sums have identical possible continuations.
Discard a sum only if some required residual coordinate falls outside
the remaining column count times its ambient interval. At step 23
the target cost matches the certified lower bound in every case.
Forest.defect_attained now proves sharpness for every listed pair
of tables. The kernel checks one run-length encoded witness per
projection after expansion, including ambient membership, length,
both totals and cost. The graph interpretation remains a Python check.

### Counting optimal projected multisets

How many ways can one attain the bound, ignoring column order and
distinctions between sign vectors with the same projected pair?
In the same order as above, tests/optima.py finds

    forest   1 1 1 1 6 1 1 1 10 12
    path     1 1 1 1 1 1 358 88 71 1 22 88 9 11 559 7 1 1 20

For a point of charge c subtract g + (h-g)c from its score. This
excess is nonnegative. With n columns, d exceptions and residual
target t left to assign, the sum of all remaining excesses must be

    score(t) - n g - (h-g)d.

Forest.optimal_excess proves the resulting single-point cap at the
initial state. In particular, zero slack restricts both classes to
their respective minimum scores. For forest case six, the score
12x + 4y at (44,108) is 960, exactly 15 times 64. All eight
exceptions must therefore be (0,0). The only supported minimizers
are (4,4) and (0,16). The first total forces eleven copies of (4,4),
leaving four of (0,16), which give the required second total.

For the general count, visit point types in fixed order and branch
on the multiplicity m of the next type. Bound m by the remaining
size of its class and, for positive excess, by the remaining slack
divided by that excess. Subtract m copies and recurse on the suffix.
Accept exactly when all columns, charges and both totals are exhausted.
Each multiset has one multiplicity sequence, so summing branch counts
counts it once. Memoize by suffix, n, d and the two residual totals.
The enumeration and uniqueness counts are Python results. Only one
witness per case is required for the formal attainment theorem.

### Fractional cost and the rounding gap

Allow nonnegative rational masses of total 23 on ambient pairs.
Charge the total mass outside the support. The exact minima are

    forest   1 6 7 3 10/3 8 2 2 2 1
    path     2 2 2 5 2 2 2 2/3 1 3 1/3 1/3 3/2 2 10/3 2 5/2 4 3/5

Exactly eight costs decrease. The largest additive saving is 2/3,
at forest 5 and paths 11, 12 and 15. In every case rounding up
gives the integer optimum proved above.

For a point (x,y) of charge f, find integers a,b,c,S with S positive
and a x + b y + c <= S f throughout the ambient set. Summing against
the masses bounds cost below by (a X + b Y + 23 c)/S for target
(X,Y). Equality requires every positive mass to lie on the plane
of equality. This argument applies to real masses too.

tests/fractional.py tries noncollinear triples. It solves the three
mass and moment equations by Cramer's rule, rejects negative masses,
then interpolates the charges on the triple and checks the inequality
everywhere. A zero mass is allowed, so the target mean may lie on
an edge. Each successful triple proves optimality independently of
the search order or completeness of the facet enumeration.

Forest.prices_checked checks all 29 certificates. Forest.fractional_optimum
proves the bound for arbitrary finite lists after clearing a common
positive denominator, verifies equality for the stored mixture and
locates the bound in the half-open interval (need-1, need]. As with
the integer costs, these conclusions use only two projected moments.


## Double stars of cliques

At zero penalty, exclude a component formed from two adjacent hub
cliques of sizes k,l, each joined completely to its own nonempty
family of disjoint leaf cliques. Allow arbitrary disjoint clique
components elsewhere. With just one leaf per side this is a four-block
path, already covered. Together with stars and paths this covers a
single tree of cliques of diameter at most three with clique tails.

For B = 6I + K, let a be the determinant of the left leaf blocks and
b their adjugate sum. Write c,d for the analogous right quantities.
Eliminating leaves leaves a diagonal 5 on hub contrasts. In the
orthonormal basis of constant hub vectors the remaining matrix is

    [ h/a       sqrt(kl) ]     h = 5a + k(a-b)
    [ sqrt(kl)  j/c      ]     j = 5c + l(c-d).

Thus positivity requires h,j and M = hj - klac positive. The component
determinant is F M with F = 5^(k+l-2). The all-ones right hand side
reduces to (sqrt(k)(1-b/a), sqrt(l)(1-d/c)). Add b/a + d/c to its
inverse quadratic form to get W/M, where

    W = (5b+k(a-b))j + (5d+l(c-d))h - kl(bc+da+2(a-b)(c-d)).

For tail determinant r and adjugate sum s the determinant lemma gives
det G / 4^22 = F ((4M-W)r-Ms). DoubleStar.schur and DoubleStar.score
verify the cleared polynomial identity and cancellation after the
two-dimensional reduction.

tests/double_star.py orders sides by total size and breaks ties by
hub size and leaf partition. Every split occurs once up to swapping
sides. Of 1,569,201 positive shifted cases, 69,298 beat the squared
record and 45 of these are squares. For all 45 the shared path audit
recomputes the full Gram determinant. It finds 11 empty column supports,
30 impossible individual moment intervals and four inconsistent systems
modulo 101. Python verifies the row combinations on the original
equations. DoubleStar.obstruction proves the resulting contradiction
for an arbitrary list of columns. The enumeration, matrix reduction
and individual certificates remain outside Lean.


## Disjoint complete joins of cluster graphs

At zero penalty consider components obtained by taking two disjoint
unions of cliques and adding all edges across the two sides. Allow
arbitrarily many components of this form and arbitrary clique tails.
A side consisting of one clique gives a sunflower. When both sides
have at least two cliques, two nonadjacent vertices on each side
induce a four-cycle. The new scan requires at least one such component.
This also covers mixtures of these cycles with sunflowers.

For B = 6I + K store (det B, 1ᵀ adj(B) 1). Given two side pairs
(a,b) and (c,d), disjoint union gives (ac,bc+ad). Complete join gives

    (ac-bd, bc+ad-2bd).

Indeed the off-diagonal block is all ones. The Schur complement on
the second side subtracts (b/a) J from its matrix, so positive
definiteness is equivalent to ac > bd for positive definite sides.
For B z = t 1, write x,y for the sums of z on the sides. Then
ax = b(t-y) and cy = d(t-x). Joins.response eliminates x,y to
obtain the second coordinate. Joins.total accumulates the solution
sums over any list of components. Joins.associate and Joins.complement
also give associativity and multiplicativity of det minus adjugate
sum under complete join.

tests/joins.py sorts components by size and side partitions, and sides
by size then partition. A join of two single cliques goes into the
tail. For the combined pair (A,H), the score is 4A-H. The scan visits
7,380,097 cases with positive definite B. Of the 401,884 scores above
the squared record in normalized units, 232 are squares.

For each square the script checks det G by Bareiss elimination. If
G = X Xᵀ and w is a column of X, then for C = adj(G) we need

    wᵀ C w = det G,      C w ≡ 0 mod 2^21 sqrt(det G).

The second condition follows from C X = det(X) adj(X)ᵀ. Subtracting
the first row from every other row of a 22 by 22 sign minor gives
21 even rows. Joins.cofactor verifies the scalar cancellation.
Divide the quadratic equation by the gcd of det G and all entries
of C before reducing modulo a power of two. Split the signs into 11 and 12 entries and fix the first sign of the
second half positive by column negation. Evaluate the two diagonal
terms and twice the cross term in NumPy int64 arithmetic. Wraparound
preserves equality modulo 2^64 (Joins.screen). Recheck every survivor
with Python integers, including the cofactor condition.

For the remaining columns use the count equation and all 253 pair
products with targets G[i,j]. A constant product forces an impossible
off-diagonal entry of ±23. Otherwise forest.certify checks a modular
contradiction against the original equations. Of the 232 squares, 32
have no surviving columns, 180 force a constant product, and 20
fail modulo 101. This excludes every above-record case in the new
family. The matrix identities,
enumeration and individual witnesses remain outside Lean.

## Closing a path into a cycle

Take one cycle of length k >= 4, replace its vertices by nonempty
cliques, join consecutive cliques completely (including last to first),
and allow any disjoint clique tail. The four-cycle overlaps the join
scan. For k >= 5 the representatives of the blocks induce a chordless
cycle, impossible in a complete join of two cluster graphs.

On block sums the quadratic form of B = 6I + K restricted to
block-constant vectors has matrix P with diagonal 1+5/m for a block
of size m and off-diagonal 1 on cycle edges, zero elsewhere.
Each within-block contrast has eigenvalue 5. Changing from normalized
block indicators to sums thus gives

    det B = 5^(N-k) d,    d = det(P) product m

on the N cycle vertices. The all-ones response is b/d where
b = d 1ᵀ P⁻¹ 1. Compute these quantities first on a path, storing
also the two endpoint diagonal entries l,r and cross entry c of
d P⁻¹, and the endpoint row sums x,y.

Border by a block of size m with coupling vector u. Write
R = d uᵀ P⁻¹ u and Y = d uᵀ P⁻¹ 1. The Schur complement is h/(md)
where h = (5+m)d-mR. Discard h <= 0 since every prefix must be
positive definite. The updated determinant and response numerator are

    d' = h,    b' = (h b + m(d-Y)^2)/d.

For a path extension use R=r, Y=y. For closure use R=l+r+2c,
Y=x+y. In the path case the endpoint data become

    l' = (h l + m c²)/d,   r' = m d,   c' = -m c,
    x' = (h x - m c(d-y))/d,           y' = m(d-y).

Indeed for right-hand side (g,t) the last coordinate w satisfies
h w = m(dt-d uᵀ P⁻¹ g). Substitute the old coordinates P⁻¹(g-uw)
into each probe. Cycles.endpoint, border and close formalize these
eliminations after clearing denominators, and square checks the
quadratic decomposition. The matrix interpretation remains on paper.

tests/cycles.py takes the lexicographically least traversal starting
at a maximum block, comparing both orientations at every maximum.
At order 11 a separate cut enumeration checks coverage and uniqueness
up to dihedral symmetry and compares every score to Bareiss elimination.
At order 23 the scan counts 766,870 positive definite shifted cases,
107,121 above the record and 68 squares. Direct determinants confirm
all 68. The joins.py tests leave 15 without columns, 47 with a fixed
pair product and 6 with a contradiction modulo 101. Thus this family
cannot improve the record. The enumeration and certificates are
computational and do not cover multiple cyclic components.

## Multiple cycle components

Allow any multiset of two or more clique blow-ups of cycles of length
at least four, with disjoint clique tails. For each shifted component
B store (a,b) = (det B, a u' inv(B) u). Block diagonal inversion gives

    (a,b) * (c,d) = (ac, bc+ad).

MultiCycles.accumulate proves the fold gives the product of determinants
and the sum of each b times all other determinants. MultiCycles.reorder
proves permutation invariance. With tail (c,d), finish checks the final
score det G / 4^(n-1) equals (4a-b)c-ad.

tests/multi_cycles.py orders cycles by total size then canonical tuple,
allowing equality. The first size is at most half the order since a
second component must fit. Later steps may use the full remainder.
Each prefix of length at least two admits every clique tail, so each
multiset occurs once. At order 14 independent compositions and
combinations with replacement recover the same multisets and Bareiss
elimination confirms every score.

At order 23 the scan finds 626,237 positive definite shifted cases.
Of 151,273 above the record, 136 have square score. Direct determinants
agree for all 136. Of these, 42 have no admissible columns, 90 force
a constant pair product and 4 fail the moment test modulo 101. This
computational exclusion complements the single-cycle scan. It does
not cover cycles connected by extra edges or arbitrary mixtures with
other non-clique components.

## Two cycles connected by a bridge

Take two cycles of length at least four, add one edge between chosen
roots, then replace every vertex by a nonempty clique. The bridge
becomes a complete bipartite join of the two root cliques. Allow an
arbitrary disjoint clique tail.

For a shifted cycle matrix A with determinant a, let u be all ones
and p the root indicator. Store three adjugate pairings

    b = u' adj(A) u,    r = p' adj(A) p,    x = p' adj(A) u.

Closing the path at a final block of size m gives r = m d and
x = m(d-X-Y) before restoring the common power of 5, where d is
the path determinant in the cycle recurrence and X,Y are its two
scaled endpoint responses to ones. Bridge.closeRoot checks the
elimination with either right hand side.

Write c,f,s,y for the corresponding data of the second cycle C
with root q. The off-diagonal block is p q'. Its Schur complement
in C is C - (r/a) q q', so the determinant is h = ac-rs.
For positive definite sides the joined matrix is positive definite
exactly when h > 0. Indeed, at fixed root sums w,z the minimum
quadratic form is a w^2/r + 2wz + c z^2/s by projection onto
inv(A)p and inv(C)q. Bridge.square completes this square.

For the inverse applied to ones, scale the solution by h. Its root
sums satisfy a w = h x - r z and c z = h y - s w. Bridge.roots
solves these equations and Bridge.response verifies that the full
adjugate sum is

    B = (h b + s x^2)/a + (h f + r y^2)/c - 2xy.

The two quotients are the sums of the diagonal adjugate blocks.
With tail pair (d,e) the score is (4h-B)d-he.

tests/bridge.py fixes the root last, quotients the remaining path
by reversal and sorts the sides by size then tuple. At order 14,
marking every possible root of the unrooted cycle representatives
recovers the same cases and direct elimination checks every score.
At order 23 there are 8,938,721 positive definite shifted cases,
579,130 above the record and three with square score above it.
Direct determinants confirm all three and none admits a column
under the joins.py tests. The next section extends this exclusion
to longer connecting paths. Lean checks the scalar
identities, while the matrix reduction and enumeration remain outside Lean.

## Two cycles joined by an arbitrary path

Insert one or more internal vertices on the bridge before blowing up
vertices to cliques. Augment the rooted state (a,b,r,x) by the integer

    z = (r b - x^2)/a.

This is the mixed coefficient of the determinant of the shifted matrix
divided by four (division applied to the matrix) with independent
rank-one updates in the root and ones directions. The determinant lemma
gives a times the determinant of the two inverse pairings, and the
original determinant polynomial has integer coefficients.

Attach a clique of size m and move the root to it. Temporarily omitting
its m-1 contrast directions gives the linear recurrence

    A = (5+m)a - m r,      B = (5+m)b + m(a-2x-z),
    R = m a,               X = m(a-x),             Z = m b.

The endpoint equations give R and X using the root indicator and ones
as probes. The border equation a B = A b + m(a-x)^2 gives B above,
and substitution yields R B - X^2 = A Z. Restore the factor 5^(m-1)
on all five entries. Reject A <= 0 by the scalar Schur complement.
Every prefix is principal so this pruning is permanent.

For a second state (c,f,s,y,w), the bridge determinant remains ac-rs.
The total response becomes cb-sz + af-rw - 2xy by substituting the
minor identities in the diagonal quotients. Both pairings are preserved
when a step moves across the cut. ConnectingPaths.cut proves this for
an arbitrary list transferred in reverse order, with identical omitted
contrast factors. Lean also verifies the border reduction, minor
invariant, scaling and diagonal quotient identity.

tests/connecting_paths.py orders the rooted cycles by size then tuple.
Only identical ends permit reversing the interior alone. At order 14
independent cuts of compositions recover every case and direct Bareiss
determinants agree throughout. At order 23 the linear and quotient
scans agreed at each interior length from 1 through 15. Of 22,203,448
positive shifted cases, 1,827,308 beat the threshold. The eight square
scores above it have 1, 2, 3, 4 internal blocks in counts 5, 1, 1, 1.
Direct elimination confirms all eight. Two admit no column and six
force a constant row product across admissible columns, impossible
since its sum would be 23 or -23. Together with the single edge scan
this computationally excludes every such path between disjoint cycles
of length at least four with disjoint clique tails. The next section treats one branching vertex. The matrix derivation and searches are outside Lean.

## Three to five cycles around a single branching clique

Take disjoint rooted rings of at least four blocks each. Extend each
root by any path of clique blocks, possibly empty, then join all final
roots to one central clique of size m. Allow a disjoint clique tail.
Six arms would require at least 25 vertices.

Before attaching the center, use the sum of root indicators as probe.
For two arms in the notation above the shifted matrix divided by four
is block diagonal. Its determinant multiplies and its three inverse
pairings add. Thus the combined state is

    (ac, bc+af, rc+as, xc+ay, zc+aw+rf+bs-2xy).

The last coordinate follows by expanding the determinant of the sum
of the two inverse pairing matrices and multiplying by ac. This avoids
division even for repeated arms. Fold from (1,0,0,0,0) and apply the
earlier step once for the center. If the resulting determinant before
contrast factors is nonpositive, all larger centers fail too since
a > 0 and 5a+m(a-r) must then have negative slope.

ConnectingPaths proves associativity, commutativity, permutation
invariance of the fold and preservation of the minor identity through
the hub. The hub_cut theorem recovers both bridge quantities when one
group of arms is detached at the center.

tests/cycle_hubs.py orders arms by size then by ring and path tuples,
allowing equality. A separate composition and multiset enumeration
at order 16 matches the three-arm scan case by case, with direct
Bareiss verification of every score. At order 23 the counts are

    arms    positive shifted    above record    square above record
       3           4,117,255         324,578                      0
       4              30,252           1,059                      0
       5                  46               0                      0

Since det G = 4^22 times the score, this computationally excludes
the family without column tests. The enumeration and matrix argument
remain outside Lean. Multiple branching vertices and side branches
ending in leaves are outside this family.

## Trees with cycles at every leaf

Take a tree with L leaves and h vertices of degree at least three.
Replace each leaf by a cycle of length at least four attached at one
root. Blow up each vertex to a nonempty clique and allow a disjoint
clique tail. Counting degrees gives L = 2 + sum(deg(v)-2) over the
branching vertices, so n >= 4L+h >= 5h+8. This bounds the number
of branching vertices by three at order 23.

For h = 2 the unique path between hubs leaves at least two arms on
each side. Enumerate each end by its total size, unordered arm list
and hub size. Order the ends by this key. Only equal ends require
a reversal test on the interior size sequence. The empty sequence
gives adjacent hubs. These conventions count descriptions up to
tree symmetries, without claiming distinct Gram isomorphism classes.

After extending the smaller end through the interior, use the bridge
determinant H and response V. With tail pair (d,e) the score is
(4H-V)d-He. ConnectingPaths.score_reverse proves the reversal rule
for the unscaled states. The omitted contrast factors have the same
product in either direction. close_score identifies this evaluation
with merging both sides at the last spine vertex, and close_valid
preserves the minor identity. stop_step justifies stopping after a
failed pivot. A nonpositive shifted principal determinant excludes
positive definiteness regardless of subsequent attachments.

tests/double_hubs.py checks every emitted score by Bareiss elimination.
For orders 18 through 23 the positive shifted counts are respectively
1, 8, 76, 559, 3672 and 21191. At order 23 exactly 2129 exceed the
record threshold and none is square.

For h = 3 every inequality is tight. The three hubs form a path
with two, one and two attached four-cycles respectively. All blocks
are singletons. Direct elimination confirms the score
436023647438635008, below the threshold 439134013916015625.
Together with the earlier bridge, path and single hub scans this
covers the stated tree family with at least two leaves at order 23.
The enumeration and its completeness argument remain outside Lean.
Ordinary pendant leaves and cycles with multiple attachment roots
are still outside this reduction.

## Two decorated vertices on one cycle

At zero penalty take a cycle of length at least four. Replace two
distinct roots by cliques of sizes m and k, retaining singleton
interiors on both arcs. Attach a nonempty multiset of pendant cliques
to each root by complete joins. Allow disjoint clique components.
The two interior lengths i,j are unordered by reflection, and the
two decorated roots are independently interchangeable by reversing
both paths. Thus sort i <= j and sort the roots by total side size,
then by (root size, pendant partition). These are descriptions of
marked cycles, without a claim about unmarked graph isomorphism.

Write M = (G+J)/4. Border M by ones with corner 4 to compute
det G / 4^(n-1). In a root clique use its coordinate sum as the
variable. Its diagonal becomes 1+5/m and its determinant multiplier
is m*5^(m-1), by orthogonal contrast elimination and rescaling.
The border coefficient is one. Eliminate the arc interiors and
pendants before the two root sums. Each nonempty arc is a positive
tridiagonal path with diagonal 6 and neighboring entries 1. For
path determinant a and adjugate responses (b,l,c,x) to ones and
endpoints as in cycles.py, subtract

    [ l c x ]
    [ c l x ] / a
    [ x x b ]

from the remaining border. This includes a single interior vertex
where both endpoints coincide. An empty arc instead adds one to
the off-diagonal root coupling. A left pendant partition with pair
(d,e) subtracts (e/d) times the outer product of (1,0,1), and the
right uses (0,1,1). All eliminated blocks are positive definite.

Let D be the product of both arc determinants, both pendant
determinants and m*k. Multiply the reduced border by D, writing
its rows as (A,C,X), (C,B,Y), (X,Y,4D-V) before the disjoint tail.
Then shifted positivity requires and suffices that A and
H = AB-C^2 be positive. With F = 5^(m+k-2), the core determinant
and ones response for M are respectively

    F H / D,    F (V H + B X^2 + A Y^2 - 2 C X Y) / D^2.

Indeed the eliminated multiplier is F D and the border determinant
scales cubically. A disjoint tail contributes its usual determinant
factor and additive inverse response. TwoRoots.lean proves the
border elimination identity, the exact two-pendant expansion and
strict positivity of the single-pendant cost when B, H and the
border determinant are positive. The cost concerns the reduced
border at fixed scale, before restoring determinant multipliers.

At order 23 tests/two_roots.py finds 3,828,285 positive shifted
descriptions, 142,953 above record and 27 squares among those.
The joins.py tests reject 7 with no admissible column, 12 by a
fixed row product and 8 by modular inconsistency. Bareiss checks
all 2,884 order-12 outputs, every 997th output starting with the
first at order 23, and all 27 square candidates. The enumeration,
matrix reduction and column exclusions remain outside Lean.
The next calculation treats three decorated roots. Larger interior
blocks remain open in this approach.

## Three decorated roots

Allow three positive root clique sizes, each with a nonempty
partition of pendant cliques, and a disjoint clique partition.
Between consecutive roots allow any number of singleton vertices.
This includes a triangle when all three arc interiors are empty.
Index each arc by the root opposite it. Rotations and reflections
of the three marked positions act as the full permutation group on
the three (arc length, decorated root) pairs. Sorting first by length,
then by decorated size and finally by root and partition gives one
description per orbit. This count need not distinguish isomorphic
matrices arising from different descriptions.

Use the two-root elimination above on each arc. For the diagonal
and ones coupling of root i, sum the contributions of the two arcs
other than i. The off-diagonal opposite i uses only arc i. Write d
for the product of arc determinants and w_i for root size times
pendant determinant. Set D = d times the product of the w_i and
F = 5 raised to the sum of the three root sizes minus three.
After multiplying the remaining border by D, write it as

    a r q x
    r b p y
    q p c z
    x y z 4D-V

Let K be the leading three by three block and u = (x,y,z)^T.
Positive definiteness of the shifted core is equivalent to positivity
of a, ab-r^2 and det K by elimination. The multiplier before clearing
denominators is F D, so the determinant and ones response are

    alpha = F det K / D^2
    beta  = F (V det K + u^T adj(K) u) / D^3.

Both divisions are checked exactly. A tail with pair (dt,bt) gives
normalized score (4 alpha - beta) dt - alpha bt.

ThreeRoots.lean proves two fraction-free condensation formulas for
the border and the exact linear change from a pendant at fixed scale.
The coefficient of the loss is the determinant on the two untouched
roots and the difference of the first root and border coordinates.
Multiplying that coefficient by det K gives the opposite principal
minor times the border score plus a square. Thus the loss is strictly
positive for a positive border with positive shifted core. This does
not compare scores after restoring the pendant determinant factor.

Burnside counting gives 34,761,430 descriptions at order 23 before
positivity filtering. For pair weight i the number of choices is the
sum of decorated root counts through size i. A transposition requires
two identical pairs and a three-cycle requires all three identical.
Averaging these fixed counts with the identity count and including
tails gives the independent baseline in tests/three_roots.py.

Of 34,742,494 positive shifted descriptions, 635,547 exceed the
record threshold. All 59 squares among them fail the existing column
tests, 16 for lack of an admissible column, 41 for a fixed row
product and 2 for modular inconsistency. Bareiss checks every 4093rd
output starting with the first, every above-record square and all
4,257 order-12 outputs. The enumeration, reduction from the original
matrix and column exclusions are computational, outside Lean.

## Optimizing a free pendant partition with determinant factors

Fix the rest of a bordered core. Write S for its determinant and C
for the coefficient of loss under the rank-one subtraction above.
For disjoint tails the update direction is just the border coordinate.
A clique of size k has determinant 5^(k-1)(5+k) and subtracts
k/(5+k) times the common outer product. Since the determinant along
this line is affine, the score after attaching a partition P is

    S A(P) - C B(P),

where (A,B) is windmill.pair. This includes the determinant factors.
After absorbing k the new coefficients, up to 5^(k-1), are
((5+k)S-kC, (5+k)C). All cliques under optimization must have the
same attachment direction.

For any fixed total, maximize over unrestricted partitions and break
ties by fewest parts. Take any two parts a >= b and absorb all others
into S,C. In units of 5^(a+b-2), the gain over merging is

    ab (S-2C).

It must be strictly positive by the tie rule. Transferring one unit
from a to b gains (a-b-1)(S-2C), so a <= b+1. Thus some maximizer
is balanced, even for signed coefficients. For each possible count
only the quotient and remainder partition is needed. Restrictions
such as requiring two petals or a positive shifted block can prevent
the merge. The unrestricted maximum still gives an upper bound.

PendantExchange.lean proves the coefficient identities, the local
optimality implication and a two-endpoint bound. The finite choice
of a maximizer and matrix interpretation are paper arguments.
For C >= 0 a point (A,B) above a chord of the lower convex chain
scores at most the better endpoint, by multiplying through by the
positive horizontal span. tests/pendant_exchange.py checks this
certificate for every omitted point through size 23. All 277 balanced
choices including the empty partition survive on the chains, out of
5,763 partitions. This chain computation is outside Lean.

For one positive shifted sunflower with at least two petals and pair
(a,b), take S = 4a-b and C = a for its free tail. At order 23 the
bound skips 107,949 of 141,549 descriptions. On passing groups the
scan retains all tail shapes for the threshold test, since a smaller
score could still be a square. Exhaustive comparison reproduces the
same ordered list of 21,062 above-record descriptions and maximum
502166381835937500. These are determinant candidates only.

## Optimizing balanced counts by quotient intervals

For a free partition of n > 0, let k be its balanced part count,
q = floor(n/k), and r = n-qk. The preceding exchange argument lets us
restrict to these partitions even when S or C is negative. Write
F(k) = S A(k) - C B(k). With D = (q+5)(q+6) and d = q(q+1),

    A(k) = 5^(n-k) (q+5)^(k-r) (q+6)^r,
    R(k) = D B(k)/A(k) = (k-r)q(q+6) + r(q+1)(q+5) = dk + 5n.

While q stays fixed, incrementing k replaces q blocks of size q+1
by q+1 blocks of size q. Thus A grows by U/V with U = (q+5)^(q+1)
and V = 5(q+6)^q. Bernoulli gives 6(q+6)^q <= (q+6)(q+5)^q,
so U > V for q positive. Clearing denominators gives

    VD (F(k+1)-F(k)) = A(k) (I - T k),
    I = (U-V)(DS-5nC) - UCd,       T = (U-V)Cd.

For C positive the first maximizer in the interval is ceil(I/T)
clipped to its endpoints. Equality gives a tie with the next count
if it lies in the interval. For C nonpositive the difference sign
can only change from negative to positive, so test both endpoints.
No comparison across a quotient change uses this formula. Starting
at k = 1, end each interval at floor(n/q) and resume one count later.
There are at most twice floor(sqrt(n)) intervals since either k or q
is at most floor(sqrt(n)). This bounds score evaluations, ignoring
the bit cost of large integer powers.

QuotientRuns.lean proves the power bound, ratio inequality, response
identity, scaled difference and margin drift, and the interval maximum
from the two adjacent sign tests. The partition reduction, substitution
of the product formulas and nonpositive-cost endpoint argument remain
paper steps. Run inside this directory with

    lean -j1 -DwarningAsError=true Hadamard/Bounds/QuotientRuns.lean
    python -B tests/quotient_runs.py

The script compares scores and least maximizing counts with all partitions
for n = 0 through 23, S = -10 through 20 and C = -3 through 3. It checks
9,202 within-interval steps through n = 151 at the exact tie and unit
perturbations of S. At n = 10000 and (S,C) = (4,1), 199 candidates
suffice. Four parts win, independently checked by direct comparison
through four and B/A >= 10000/2005 > 4 for every balanced count above
four. This optimizes the unrestricted score only. Retain the full
threshold scan when looking for smaller square values.

## Strict convexity across quotient changes

Every balanced count is exposed on the lower convex chain for every
n > 0. This removes the quotient interval loop for unrestricted maxima.

Interpolate in real k from 1 to n using the same formulas for A and
H = B/A, with r = n-qk now real. At k = n/q both neighboring formulas
give A = 5^(n-k)(q+5)^k and H = kq/(q+5), so both are continuous.
On each open piece the derivatives of log A and H are respectively

    L_q = log((q+5)^(q+1)/(5(q+6)^q)),   h_q = q(q+1)/((q+5)(q+6)).

Both sequences start at zero for q = 0. With x = q+5, subtract the
preceding terms to get

    ΔL_q = q log(1 + 1/(x²-1)),   Δh_q = 10q/((x-1)x(x+1)).

In particular A strictly increases. Integrating 1/(1+t) between 0
and z gives z/(1+z) < log(1+z) < z for z > 0. Hence

    10/x < Δh_q/ΔL_q < 10x/(x²-1).

The next upper bound is below the current lower bound since
x³ < (x²-1)(x+1). Thus h_q/L_q strictly decreases with q, being
a running average of strictly decreasing ratios with weights ΔL_q.

Now use A as horizontal coordinate. On each piece

    dB/dA = H + h_q/L_q.

This increases strictly within the piece and jumps upward as q drops.
Integrating on either side of any interior count gives strictly ordered
secant slopes, even if one step crosses several breakpoints. In particular
for d_i = A(i+1)-A(i), u_i = B(i+1)-B(i), we have

    d_i > 0,    u_i d_(i+1) < u_(i+1) d_i.

For C > 0 binary search for the first i with S d_i <= C u_i, using
n as sentinel. This gives the least maximizing count by the exchange
argument above. Equality exposes exactly the two adjacent balanced
counts. For C < 0 apply the sign implication to the negated score,
so a rise forces all later steps to rise. For C = 0 use monotonicity
of A. Both cases need only the endpoints. At n = 10000 positive cost
takes at most 14 edge comparisons plus one final score evaluation.
This counts evaluations only and still excludes constrained searches.

GlobalSlopes.lean checks the increment numerator, separation inequality,
weighted ratio update and discrete sign and maximum arguments conditional
on the secant inequalities. The interpolation and logarithm proof above
remains on paper. The script checks all 11,175 consecutive triples through
n = 151, tests each edge at equality and compares unit perturbations with
the quotient algorithm. This includes 2,123 quotient-changing edges.
It also repeats the signed exhaustive partition comparison through 23.

    lean -j1 -DwarningAsError=true Hadamard/Bounds/GlobalSlopes.lean
    python -B tests/global_slopes.py

## Positive forest maxima reduce to clique partitions through order 23

For each size n and exact flower count k retain the lower convex chain
of pairs (a,b) from forest.py. For k = 0 use all clique partitions.
Otherwise choose a flower size m, combine its chain with the state
(n-m,k-1), pool all m and take the lower chain again. Ordered choices
repeat some forests harmlessly. The disjoint product with (d,e) sends
(a,b) to (ad,bd+ae), so maximizing S a - C b after this product uses
coefficients (Sd-Ce,Cd) before it. The second stays nonnegative and
the first may have either sign. Thus both factors can be compressed
successively. ForestEnvelope.lean proves the score identities, coverage
under products, pooling and successive reductions.

Pooling all counts gives a stronger finite result. For every n from
1 through 23, tests/forest_envelope.py checks that every pooled vertex
outside the clique chain satisfies

    0 < a < x,    xb >= ay,    (x,y) = 5^(n-1) (5+n,n).

Here (x,y) is the single clique. For C >= 0 we have
x(Sa-Cb) <= a(Sx-Cy), so any positive score at such a vertex loses
strictly to the clique (positiveScore in Lean). Hence whenever the
unrestricted forest maximum is positive, a balanced clique partition
attains it. This applies also after fixing an external disjoint core.
It does not preserve square scores or impose a minimum flower count.

At n = 23 the pooled chain has 34 vertices. The chains for k = 0
through 7 have respectively 23, 31, 26, 25, 21, 16, 10 and 4 vertices.
The independent unordered scan checks every vertex occurs and every
description lies on or above its chain by integer interpolation.
The maximum of 4a-b is 505570220947265625 overall and 497969648437500000
for at least two flowers. The enumeration and hull checks are outside Lean.

## Positive maxima over all cographs through order 30

For B = 5I + A + I with A the simple adjacency matrix, retain only
positive definite B. Write (a,b) = (det B, 1' adj(B) 1). For every
cograph of order 1 to 30 and every positive score sa-cb with c >= 0,
some disjoint union of cliques of the same order matches or beats it.
In particular the order-23 maximum of 4a-b remains 505570220947265625
even allowing arbitrary nesting of complete joins and disjoint unions.
This does not transfer a square or column constraint to the replacement.

Induct on a binary construction from singletons. Both children are
positive definite by restriction. Disjoint union permits successive
replacement since the pulled-back cost is multiplied by the other
determinant. The resulting partitions concatenate. For a complete join
with (d,e) the off-diagonal block is all ones. Schur complementation
subtracts (b/a) J from the second block, so feasibility is exactly
H = ad-be > 0. The response numerator is K = bd+ae-2be by the
two-block response equations in Joins.lean. Put F = sH-cK. Then

    F = (sd-ce)a - Lb,    L = se+c(d-2e),
    LH = eF + ca(d-e)^2.

Since e > 0 and F > 0, L is strictly positive. Apply induction on the
first child with these coefficients. The same identity with the new
a,b forces the new H positive, even if d < e. Swap children and repeat.
Thus only complete joins of two clique partitions need a finite check.
ForestEnvelope.lean proves this implication in completeClosure and the
disjoint step in unionClosure for integer coefficients. The identities
and inequalities also work over the reals on paper.

For each total order tests/cographs.py builds the lower chain of all
clique partitions. For every feasible join below its first abscissa
it compares K/H with the first vertex's ratio, as in positiveScore.
Otherwise it verifies the vertical or interpolated lower bound at H
by integer cross multiplication. A chord score is a weighted average,
so one endpoint suffices. At order 23 the three cases count 2632, 21
and 2553 respectively, with 27614 infeasible pairs. At order 30 they
count 4277, 27 and 8555 with 276189 infeasible pairs. Counts identify
swapped children and include joins of single cliques. Enumeration,
the matrix interpretation and cotree induction remain outside Lean.


## Substitution into an induced four-vertex path

Through order 23 the same positive-score domination holds for graphs
built recursively by union, complete join and substitution into P4.
In the last operation replace each vertex by a nonempty child and put
all edges between consecutive children only. This includes induced P4s.
Consequently the order-23 maximum remains 505570220947265625.

To replace one child (a,b), let C be the exterior shifted matrix,
v the indicator of its neighbours outside the child and u all ones.
Write d = det C and e,r,t for the products of adj(C) against (u,u),
(v,v),(u,v) respectively. Then r > 0 since v is nonzero. Set
w = (er-t^2)/d, integral by taking the determinant of C bordered
by the two probes with a zero 2 by 2 corner. Eliminating the exterior
subtracts (r/d)J from the child and scales its forcing by 1-t/d.
Thus positivity is equivalent to H > 0 given positive definite blocks,
and the combined response numerator K satisfies

    H = da-rb,    dK = eH+b(d-t)^2,    K = ea+(d-2t-w)b.

For F = sH-cK the coefficient of -b is L = sr+c(d-2t-w).
Then LH = rF+ca(d-t)^2. As in the complete join argument this gives
L > 0 and preserves H > 0 under improvement. ForestEnvelope.Exterior
proves the arithmetic in pull, bound and replaceModule. Recompute the
exterior after each replacement. All four children can therefore be
reduced to clique partitions before testing the path node.

Split at the middle edge. For outer and inner partitions (a,b),(j,l)
the half has probes on its inner module and data

    (d,e,r,t,w) = (aj-bl, bj+al-2bl, al, (a-b)l, bl).

These follow by eliminating the outer block. For two halves indexed
1,2 the bridge has determinant H and response numerator K given by

    H = d1 d2 - r1 r2,
    K = e1 d2 + d1 e2 - w1 r2 - w2 r1 - 2 t1 t2.

Indeed eliminating half 1 leaves a rank-one subtraction with coefficient
r1/d1 and forcing u2-(t1/d1)v2. Rank-one inversion gives the cleared
response identity in bridgeResponse, which together with halfMinor
checks the simplification in Lean. The matrix derivation, recursive
induction and finite comparisons are outside Lean.

tests/path_modules.py rejects nonpositive halves, identifies reversal,
and applies the cograph chain certificates at orders 4 through 23.
At 23 the bridge fails positivity 2067726 times. The below, equal and
chord cases count 372811, 18 and 419375. The largest reduced path score
is 389862060546875000 at ((5,5),(1,),(1,),(6,5)). This bounds the
top-level P4 case even with recursive children. Since this is below
662671875^2, a top-level P4 cannot beat the record. Bareiss elimination
checks both H and K for every feasible representative through order 10
and for a maximizer at each order. Domination alone still leaves the
square and sign-factor questions open.

## Five-vertex paths and cycles through order 23

The same positive-score induction now allows P5 and C5 nodes alongside
union, complete join and P4. Every child has a nonempty exterior probe.
After reducing a child to a clique partition, maximize its pulled-back
linear score on the lower chain at its order. This is legitimate because
the coefficient of minus b is positive and the replacement argument
preserves definiteness. Repeat with the new exterior for each child.
The following finite tests thus suffice for the enlarged recursive class.

For P5, start each outer child with (d,e,r,t,w) = (a,b,b,b,0).
Attaching its neighbour (a',b') gives H,K as above. With the probe
moved to the neighbour the new data are

    (H,K,d b',(d-t)b',e b').

Indeed the inverse on the new block is the inverse of its Schur
complement, giving probe response d b'/H. The mixed response has
the additional forcing factor 1-t/d. The cleared response identity
then gives the last coordinate. For disjoint arms concatenate the
probes. Determinants multiply and each of e/d,r/d,t/d adds by block
diagonality. Expanding the minor gives

    w12 = w1 d2 + d1 w2 + e1 r2 + r1 e2 - 2 t1 t2.

This works for arbitrary rooted tree branches. ForestEnvelope.Exterior
checks the minor under both operations and evaluates the P5 witness.
tests/path_five.py attaches the middle child last, identifying arm
reversal. At 23, among pairs of positive definite arms, 1443701
centers fail positivity. The below, equal and chord counts are 383765,
12 and 304500. The maximum 389099121093750000 occurs with two disjoint
K5s at each end and three singleton children.

For C5 eliminate each child's internal directions orthogonal to its
ones vector. Equivalently the determinant lemma gives H as the
determinant with diagonal a_i and neighbour entries b_i in row i.
The leading minors have the same reduction on prefixes, so testing
their signs suffices given positive children. Subtracting J gives
H-K by the rank-one identity. Its reduced diagonal is a_i-b_i and
its off-diagonal entries are -b_i along the complementary pentagon.
Pentagon.lean checks a cofactor column and the balanced two-clique
formula. The finite search also covers nonclique children after reduction.

tests/cycle_modules.py minimizes the tuple among traversals starting
at a largest child. This agrees with requiring the second size to be
at most the last. Maximizing instead had omitted unequal neighbours
of a unique largest child. Burnside counts independently check the
number of representatives at every order. At 23 there are 52294 below,
3 equal, 6960 chord and 411070 infeasible cases. The maximum is
278949737548828125 for two nonadjacent K10s and three singletons.

Both top-level bounds are strictly below 662671875^2. The enlarged
class retains the overall order-23 maximum 505570220947265625.
Both scripts check direct determinants including the bordered response
through order 10 and for each winning witness. The matrix reductions,
enumerations and recursive argument remain outside Lean.

## All substitution templates on at most five vertices

The order-23 maximum remains **505570220947265625** for graphs built
from singletons by arbitrary recursive substitutions with at most five
children per node. This is the class of modular-width at most five
(with unrestricted unions and joins implemented by binary nodes).

Indeed a proper module of size at least two can be built separately
and contracted to one vertex, since every outside vertex sees all of
it or none. Both smaller templates can then be decomposed in turn.
tests/roof_modules.py checks every labeled graph of orders 3 through 5
for such modules and compares the surviving sets with permutation
orbits. There are 0, 12 and 192 survivors respectively. Beyond P4, P5
and C5 the only templates needed are the bull and the house. Each
vertex has a neighbour, so the same positive-score replacement proof
as for P4 reduces each child to a lower-chain vertex.

Number the children from zero. Start with edges 02, 13, 23, 24, 34
and optionally add 01 (flag l). These give the bull and house.
Write a,b,c,d,e for the child determinants and x,y,z,u,v for their
response numerators. In the reduced matrix the diagonal consists of
the determinants and each edge carries its row's numerator. Eliminate
0 and 1 together. With

    p = ab-lxy,    q = cp-zxb,    r = dp-uya,
    s = cdp-dzxb-cuya-zu(ab-(1-l)xy),

the new inner block has rows (q,zab) and (uab,r), divided by p.
Its determinant is s/p. The roof sees both inner vertices, hence

    H = es-v(zr+uq-2zuab).

Test p,q,s,H for strict positivity as in the C5 reduction. To compute
H-K subtract the all-ones matrix before reduction. This subtracts the
numerators from the diagonal and negates the weights on complementary
edges, cancelling the original edges. The bull complement is another
bull in order 2,3,1,0,4 and the house complement is the path 2,1,4,0,3.
The polynomial formulas work even when a complementary pivot vanishes.

At order 23 reflection gives 2345057 representatives for each template.
The script checks this orbit count at each order by averaging the
identity and reflection fixed counts. Full and bordered determinants
are checked through order 10 and for each order's maximizing witness.

| Template | Below | Equal | Chord | Infeasible | Maximum 4H-K |
| --- | ---: | ---: | ---: | ---: | ---: |
| Bull | 430011 | 36 | 269834 | 1645176 | 378417968750000000 |
| House | 152493 | 7 | 18067 | 2174490 | 279357910156250000 |

Both are below 662671875^2. The bull witness has two disjoint K5s
at each outer vertex and three singletons. For the house put cliques
of sizes i,j at vertices 1,4 and singletons elsewhere. After removing
5^(i+j-2) the score is 18300+1860i+2050j+158ij. For i+j=20 the gap
from 73232 is 32(i-9)^2+126(i-9)(i-10), giving the unique split
(9,11) in this family. Roof.lean proves this integer maximum, the
inner determinant identity and the scaled final cofactor solve.
The classification, envelope scans and matrix interpretation remain
outside Lean. Larger primitive quotients remain open here.

## Adding substitution into a six-vertex path

Allow P6 as an additional recursive operation alongside every template
on at most five vertices. Through order 23 the positive-score envelope
is still the clique-partition envelope. In particular the enlarged
class has order-23 maximum **505570220947265625**. This does not cover
all six-vertex templates.

For the inductive step each of the six positions has a neighbour, so
the P4 exterior argument reduces each child to a lower-chain vertex.
Read an oriented path from its outer end. Use the P4 state (d,e,r,t,w)
with the second probe supported on the last child. Start at (1,0,0,0,0).
Appending a child (a,b) gives

    (da-rb, ea+(d-2t-w)b, db, (d-t)b, eb).

Indeed after eliminating the prefix, the new end probe is unchanged
and the ones probe there is scaled by (d-t)/d. The last coordinate
follows from the second-minor relation. Cache triples from each end,
rejecting nonpositive leading determinants. For a second triple
(c,f,s,y,z) read inwards from the right, the final pair is

    H = dc-rs,    K = ec + df - ws - rz - 2ty.

The remaining definiteness test is H > 0 by the rank-one coupling
of the two positive halves. ModulePath.lean proves the border identity,
preservation of dw = er-t^2, the cached triple formula and equality of
the split and sequential calculations for any cut of any path. Its
proof moves one child at a time across the cut without division.

At order 23 the scan rejects 2415881 reversal classes at a half and
2993782 at the cut. Of the rest, 2747211 pass the below-range test,
9 the equal-determinant test and 2580207 the chord test. The largest
P6 score is **399917602539062500**, attained with endpoint partitions
(5,4) and (5,5) and four singleton interiors. The script compares
counts with reversal averaging at every order, including the fixed
triples mirrored at even orders. It checks both determinants directly
for feasible representatives through order 10 and each maximizing
witness. The matrix interpretation and enumeration remain outside Lean.

## Closing the recursive class under paths of arbitrary length

Through order 23 we can now allow **every path** as a substitution
template, together with all templates on at most five vertices. The
positive-score envelope remains that of clique partitions, with the
same order-23 maximum 505570220947265625. This is a statement about
the recursive class. General prime templates beyond five vertices
remain outside the argument.

Induct on order. At a path node of length l >= 7 (counting positions),
each child is smaller and has a neighbour. Apply the P4 exterior
replacement above separately at each position for the given positive
score. It suffices to cover all oriented words of lower-chain vertices.
For every prefix, eliminating the preceding positive block leaves the
next positive child minus a nonnegative rank-one update. At most one
eigenvalue can become nonpositive, so the determinant sign decides
feasibility at that step. A failed prefix is a principal submatrix of
every extension. For every surviving word of length at least seven,
paths.c tests the ray or chord inequality of cographs.certify at its
own order. Together with the shorter templates this closes the induction.

There are i chain vertices at each size i through 23, checked when
loading the tables. Thus the word count at (n,l) is the coefficient
of z^n in (z/(1-z)^2)^l, namely binom(n+l-1,n-l). At order 23 alone
this gives 1809437921 words of length at least seven before pruning.
The Python driver checks both the number of attempted extensions and
the full word count by attaching arbitrary suffixes to first failures.
It recomputes a maximizing witness for each of the 153 pairs
7 <= l <= n <= 23 using unbounded integers and direct determinants.

For the reduced words at order 23 the largest 4d-e over l >= 7 is
**469715738251250000** at l = 17. The two end children are K4 and
all fifteen interior children are singletons. The maximum falls to
469363137317440625 at l = 18 and 454403628463997520 at l = 23.
At order 23 every reduced word with at least 15 positions is feasible.
At 14 positions exactly 714 of 94143280 words fail.

For arithmetic safety the input bounds are a <= 6^i and
b <= i 6^(i-1). On accepted prefixes of order n, d <= 6^n by
Hadamard and the scan explicitly checks 0 < e <= 2^63-1.
We have r <= n 6^(n-1) < 2^62 and t^2 <= er by the two-probe
Gram inequality, so |t| < 2^63. In the next step w times the new b
is zero or bounded by (2^63-1) 23^2 6^20 < 2^124, since w uses the
previous child factor b and an earlier nonempty prefix. All other
individual products in the expanded update and chord tests are below 2^126
in magnitude (the new child has b < 2^62 and a < 2^60).
Grouping the terms as in the code, the update for e is bounded in
absolute value by 2^123 + 2^122 + 2^126 + 2^124 < 2^127.
These bounds justify signed 128-bit intermediates. Positive scores
fit signed 64 bits since 4*6^23 < 2^62.

ModulePath.lean proves prefix decomposition, positivity at the end
of a feasible run, monotonicity of e/d, transfer of linear score
bounds across rays and chords, and the exact peak witness arithmetic.
The exhaustive scan and the matrix interpretation remain external.

## Closing the recursive class under cycles of arbitrary length

Through order 23 the positive-score envelope is unchanged if we allow
all cycles alongside all paths and all templates on at most five vertices.
In particular the maximum of 4d-e remains 505570220947265625 in this
class. As for paths, induct on order and use exterior replacement one
child at a time. Every cycle position has a neighbour. Only cycles of
length at least six with lower-chain children remain to be tested.

Remove one child (a,b). Run the path recurrence in both directions on
the remaining k positions, obtaining p and q with common d and e.
Let c be the adjugate pairing between the indicators of the first
and last children. For one child it is b_1. When a new last child is
attached, the inverse off-diagonal block pairs the first probe with
the old last probe, times minus the new child's updated response.
That response is d_old b_new / d_new by the rank-one inverse formula.
Multiplication by d_new therefore gives c_new = -c_old b_new. Thus

    c = -product_i (-b_i),
    r = p.r + q.r + 2c,    t = p.t + q.t,
    H = da - rb,           dK = eH + b(d-t)^2.

Indeed the neighbour probe is the sum of the two endpoint indicators.
Reject a failed path prefix or H <= 0 by the same Schur complement
test as for paths. Otherwise test (H,K) against the chain at its
order, using (0,0) as the left endpoint for the initial ray.

The generator in rings.c orders letters by size then chain index.
It retains prefixes maximal against their shifted suffixes (comparing
only the overlap). With current least period p the next letter can
equal the periodic continuation, preserving p, or be smaller, breaking
every existing proper border and resetting p to the new length.
A larger letter loses to the shift by p. When p divides the length
the word repeats its maximal primitive block and is maximal under
rotation. This gives distinct rotation classes. As a coverage check,
rings.py independently counts the orbits by averaging fixed words
over rotations. A shift with g = gcd(length,shift) repeats a block
of g letters length/g times, so the path word formula applies at
the correspondingly divided order. Reflections are not quotiented.

All 294246497 classes through order 23 were tested, including
177406321 at order 23. Direct full and bordered determinants check
a maximizing witness at every one of the 171 (order,length) pairs.
At order 23 exactly 67 classes fail at length 14 and none fail above
it. The largest reduced cycle score for lengths 6 through 23 is
**459217440903708625** at length 20. Three K2 children have gaps of
2, 2 and 13 singletons around the cycle. Lengths 19 and 21 give
458602037957058125 and 458982306027868125 respectively.

The path arithmetic bounds above apply in both directions. Each
b_i <= 6^i, so |c| <= 6^(n-i) for a removed child of size i.
Each endpoint r is at most (n-i)6^(n-i-1), keeping the products in H
within signed 128 bits. Before squaring, the scan checks |d-t| < 2^62.
It also checks |d-t| <= 32*6^(23-i) before multiplying the square
by b <= i*6^(i-1), giving at most 1024*6^44 < 2^124.
Since H <= 6^23 and e < 2^63, the dividend fits. The quotient must
be exact, positive and below 2^63. ModulePath.lean proves the signed
product update, reversal invariance, the closure identity under the
two-probe invariant and the peak score arithmetic. Matrix derivations
and the exhaustive enumeration remain outside Lean.

## Thin spiders with arbitrary substitutions

The same positive-score envelope through order 23 survives adding thin
spiders to the preceding recursive class. A template has k body vertices
forming a clique, each with one private foot. Substitute a nonempty child
at every vertex. The cases k = 1,2 are a join and P4. For k >= 3 every
position has a neighbour, so the exterior replacement argument above
reduces all children to lower-chain vertices by induction on order.

Let u indicate all vertices and v all body children. Subtract vv' from
B = 6I + A to obtain a block diagonal matrix M indexed by legs. Record
the coefficients

    det(M + x uu' + y vv') = d + xe + yr + xyw,
    t = u' adj(M) v.

Restoring the body gives determinant d+r and numerator e+w. For one
body (a,b) and foot (c,f), the update to their direct sum on the two
child indicators has coefficient matrix [[-1,1],[1,0]]. Adding x to
every entry and y to the top left, then taking the two-dimensional
determinant lemma gives

    (d,e,r,t,w) = (ac-bf-bc, bc+af-3bf, bc, b(c-f), bf).

Here t follows by differentiating in the direction uv'+vu' and halving.
For two disjoint shifted blocks p,q the determinants multiply. Each
of e,r,t follows the product rule since the inverse pairings add.
Using dw = er-t^2 from the two-probe determinant lemma gives

    w = w_p d_q + d_p w_q + e_p r_q + r_p e_q - 2 t_p t_q.

These polynomial identities extend to singular blocks by perturbing
both diagonals by epsilon I. This matters even at order 11. Independent
sets of sizes four and three as one body and foot give d = 0, yet with
two singleton legs the restored pair is (156950784,177246144).

Test positive definiteness after each whole leg. With previous restored
determinant D and body numerator r, eliminating the previous graph and
the new foot leaves the new body minus (r/D + f/c)J. Its positivity
is equivalent to D(ac-bf)-rbc > 0, precisely the new restored determinant.
Failed prefixes remain principal submatrices of every extension.

The scan orders legs by size and then by child indices, allowing repeats.
There are sum_i i(m-i) = binom(m+1,3) leg types of size m since each
order i has i chain vertices through this range. Independent coefficient
counts from the multiset generating function in tests/spiders.py agree
for every order and leg count, including extensions of failed prefixes.
Of 29498677 multisets, 6526323 fail positivity. Every survivor passes
the exact chain inequalities. Full and bordered determinants independently
check a maximizer for each order and leg count. At order 23 the best
score for k >= 3 is **418569410400390625**, attained with singleton
bodies and clique feet of sizes 3,3,4,4,4. The recursive maximum thus
remains 505570220947265625.

Spider.lean proves the arithmetic invariant, invariance under permutations,
the Schur determinant identity, the obstruction from two singular blocks
and the example and peak evaluations. The matrix interpretation and
exhaustive upper bound remain outside Lean.

## Thick spiders with arbitrary substitutions

Keep the clique of bodies, but join each foot to every body except its
partner. For k >= 3 the same neighbour argument permits lower-chain
children. For k = 2 exchange the feet to recover P4, and for k = 1
take a disjoint union.

Use separate indicators v for bodies and z for feet. Subtract
vv' + vz' + zv' from B. This leaves independent legs with update
matrix [[-1,-1],[-1,0]] on the child indicators. Using the preceding
five coefficients with probes (v,z), a leg has state

    (ac-bf-bc, bc, af-bf, bf, bf).

Indeed an arbitrary symmetric update [[x,h],[h,y]] on these probes
gives determinant d + xe + 2ht + yr + (xy-h^2)w. Apply this first to
the unshifted child pair with the negative update above, then use
the same disjoint merge as for thin spiders. Restore with (x,h,y)
equal to (1,1,0). Differentiating along (1,1,1) gives the numerator.

    D = d+e+2t-w,    N = e+r+2t-w.

The restored body numerator is e, and its mixed pairing with all
vertices is e+t-w. Thus Dw = Ne-(e+t-w)^2. To append a leg to a
positive prefix, insert its foot first. It sees only the old bodies,
giving minor F = Dc-ef. Then insert its body, which sees precisely
the old vertices. The new determinant is

    aF - b(Nc-wf).

Both insertions couple through one indicator, so each Schur complement
is a positive child minus a positive semidefinite term of rank at most
one. Hence testing F and the final determinant for strict positivity
suffices. The scan tests bF using the stored bc and bf, since b > 0.
Spider.lean proves this equivalence, the block invariant, the restored
pairing identity and the determinant recurrence without division.

There is an absolute cutoff. Select one representative per child and
put weight 3 on each body and -5 on each foot, zero elsewhere. The
quadratic form is k(204-21(k-1)), strictly negative from k = 11 on.
Thus the empty groups in the enumeration are forced by the template.

For three singleton bodies with clique feet of sizes i,j,k, divide out
5^(i+j+k-3) from the score. Each reduced leg uses (6,1,5+i,i) or
its analogue. The normalized score expands to

    90625 + 9875(i+j+k) + 840(ij+ik+jk) + 16ijk.

Moving one vertex from j to i gains (j-i-1)(840+16k) whenever
j >= i+2. By symmetry a maximizing triple at fixed total must be
balanced (over all triples, even before testing positivity). At order
23 this gives 6,7,7 and score 308646392822265625. The cutoff sign,
expansion, strict improvement and value are checked in Lean.

The thick scan through order 23 checks 29498677 multisets. Of these
12718292 fail positivity. Every survivor passes the lower-chain tests,
so adding thick spiders preserves the recursive maximum 505570220947265625.
At order 23 the balanced example above attains the best thick score
among all tested substitutions with at least three legs. For ten legs
six of eighty multisets survive, but even their best score is negative
(-22559269272246000). The scan therefore distinguishes a negative
maximum from an empty group. As for thin spiders, enumeration and the
direct determinant checks for group winners are Python evidence.

## Sharp positive-score cutoffs with singleton bodies and clique feet

For k >= 3 and order n >= 2k, at most k candidates suffice to maximize
the **positive** thick score (return zero if none exists). Choose the
number of feet larger than one and split the n-2k extra vertices as
evenly as possible among these feet. Include the all-singleton case
when n = 2k. At order 23 and k = 4 the winner has sizes 1,1,8,9
and score 239933227539062500. Balancing all four would miss it.

To see why the search works, put C = B-J/4. Positive score with B
positive definite is equivalent to C positive definite by rank-one
subtraction, since the score is 4 det C. In each foot of size m the
sum-zero directions contribute 5^(m-1). On normalized constant
directions the entries of C vary continuously for real m > 0, with
diagonal 5+3m/4 and off-diagonal couplings scaled by sqrt(m) per
incident foot. Thus the reduced determinant formula extends to real
sizes (after factoring the square roots the identity is polynomial).

Hold all but two feet fixed, with merged context (d,e,r,t,w). Changing
i,j to i+h,j-h changes the reduced score by

    h (j-i-h) (48d-72e-40r+144t-48w).

For 2 <= i <= j-2 and positive last factor, move to h = 1.
Otherwise move to h = 1-i. Throughout either interval the change is
nonnegative. The compressed C therefore stays positive definite by
continuity, since no eigenvalue can cross zero. Among positive maximizers
choose one maximizing the sum of squared sizes. The first move would
improve its score and the second would increase that sum without loss.
This proves the candidate rule. Spider.lean proves the transfer identity,
integer exchange and sign arithmetic. Continuity and extremal selection
are paper arguments.

The largest feasible orders for k = 7,8,9,10 are respectively
**52, 24, 20, 20**. At each endpoint one enlarged foot (possibly
still a singleton) suffices. At the next order thick_exchange.py
checks all candidates fail. Deleting extra foot vertices preserves
positive definiteness by principal restriction, excluding every larger
order. For k = 3 through 6 there is no upper cutoff. Start with the
positive singleton example and enlarge one foot continuously. The
reduced score stays positive by the affine formula and positive slope
in ray_signs, so the same continuity argument applies. Lean checks
the one-variable signs for all eight leg counts. The finite positivity
checks are external. The script also compares with all 7839 partitions
through order 32 and direct determinants through order 16.

## Unique positive thick optimizer at every order

Keep the singleton bodies and clique feet above. Write X = n-2k and
call a foot active if its excess m-1 is positive. Whenever a positive
score is feasible the following list gives the unique maximizing
multiset of **excesses**, padding with zeros to length k.

* For k = 3 split X evenly among three feet, rounding apart by at most one.
* For k = 4 split X evenly among two feet, except that X = 3 gives
  (0,1,1,1).
* For k >= 5 place all X on one foot.

Here is a proof that also removes the finite candidate exclusions from
the cutoff argument. For a context of l legs the merge recurrence gives

    d > 0,    29e >= 6l d,    29t >= l d,    r = 5t,    w >= t.

Indeed each new leg adds (5+m)/(25+4m) to e/d and m/(25+4m)
to t/d, minimized at m = 1. The cross term in the update of w
is 5me + (25+3m)t, hence nonnegative. Consequently the transfer
coefficient S satisfies

    29 S <= 29(48d - 72e - 104t) <= (1392 - 536l)d.

For k >= 5 every pair has l >= 3. Moving all excess from one
active foot to another gains exactly minus S times the product of
their excesses, strictly positive. Label the smaller foot first so
the entire transfer interval is nondecreasing. Thus if any positive
configuration exists, the single enlarged foot is positive and uniquely
optimal up to permutation. The affine ray signs now exclude all larger
orders directly. For feasibility up to each endpoint one can start at
the singleton configuration (checked by the insertion tests) and use
positivity along the affine interval. The representative obstruction
still excludes k >= 11.

For k = 4 the other two excesses x,y give

    S = 6496 - 3264(x+y) - 1024xy.

This is negative exactly when x+y >= 2 and strictly positive otherwise.
Four active feet therefore admit concentration of any pair. With three
active feet and X >= 4, leave a foot of excess at least two untouched
and concentrate the other two. With at most two active feet, balance
their excesses using the two zero feet as context. At X = 3 this
leaves (0,0,1,2), which improves strictly by splitting the two with
a zero in context (0,1). All moves preserve positivity by the interval
argument above. For X other than three the reduced optimum is

    3512016 + 265756 X + 6496 floor(X/2) ceil(X/2).

At three it is 4325508. Feasibility follows from the positive k = 4
ray. For k = 3 the earlier balancing move has positive coefficient
throughout, and the ray again supplies a positive starting point.
Multiply reduced scores by 5^X.

Spider.lean proves the context inequalities by list induction, strict
concentration, and the four-leg sign and value formulas. The matrix
continuity argument and classification by active feet remain on paper.
The function optimum in thick_exchange.py compares the formula with
the previous candidate search through order 100 and checks uniqueness
against all partitions in the earlier order-32 audit.

## Strict ordering across thick leg counts

For singleton bodies and clique feet, let M(n,k) be the best positive
thick score at order n with k legs, or zero if none exists. For n >= 6
and 3 <= k < floor(n/2),

    M(n,k+1) > 0  implies  M(n,k) > M(n,k+1).

Thus the unique global maximizing multiset has three feet of sizes as
equal as possible summing to n-3. At order 23 these are 6,7,7 with
score 308646392822265625. This argument does not rank arbitrary body
or foot substitutions.

To prove the comparison, work in units of 5^(n-2(k+1)). Losing one
leg at fixed order multiplies the reduced score by 25 in these units.
Write R(k,m) for the reduced signed score with one foot of size m
and the rest singletons. For 4 <= k <= 9 the larger leg count has its
positive optimum on this ray, with m = n-2(k+1)+1. The difference

    25 R(k,m+2) - R(k+1,m)

is affine in m. Both its value at one and its first difference are
strictly positive for each of the six k (Lean margin_data and
fewer_legs). The fixed-k formulas therefore give the comparison
directly for k >= 5. At k = 4 the optimal reduced score dominates
the ray by the nonnegative product term, with the exceptional value
4325508 also exceeding R(4,4) = 4309284. The representative obstruction
handles k+1 >= 11.

For the four-foot optimum (1,1,1+x,1+y), compare the three feet
(2,2+x,1+y) at the same order. The gain in the same units is

    157584 + 44919 x + 66719 y + 15304 xy.

It is positive even before balancing the three feet. For the exceptional
(1,2,2,2) use (2,3,3) instead. Lean three_over_four and
three_over_exception verify these inequalities. The deduction uses
the preceding paper proof of the fixed-k classification and feasibility.

The ranking audit in thick_exchange.py interpolates the signed rays
from full determinants, retaining the negative second sample for ten
legs. It checks the affine comparisons and tests the ranking through
order 500, reevaluating each positive winner by the insertion recurrence.

## Exact gap to the second thick multiset

In the same singleton-body, clique-foot family, for every n >= 8 write

    n-5 = 3x + r,   0 <= r <= 2,   y = x+r.

The unique second multiset is (x,y,x+2). Its score falls short of
the maximum by exactly (840+16y) 5^(n-6). At order 23 the second
feet are (6,6,8) with score 307932281494140625. Orders 6 and 7
have only one multiset each.

For sorted triples, spread at most one characterizes the winner.
Among the others, spread two determines the triple uniquely by the
displayed division. Lean spread_two proves strict improvement down
to this spread by recursion. For spread at least four, balance the
extremes once and sort. This also works at spread three with a
repeated endpoint. At spread three with an interior middle entry,
balance the adjacent pair differing by two, leaving the third entry
fixed. This avoids landing on the winner. Finally the spread-two
triple balances to (x+1,x+1,y) with the stated gain (second_gap
and runner_up). Feasibility follows by splitting the positive
three-leg ray (1,1,n-5) into the target triple, first filling x
and then y from the largest entry. Each transfer stops before or
at equality of the moving pair, so the earlier interval test applies.

To exclude all higher leg counts it suffices by strict ordering to
beat the four-leg optimum with some unbalanced triple. For four feet
(1,1,1+u,1+v) compare (1,2+u,2+v). In units of 5^(n-8) the gain is

    157584 + 44919(u+v) + 14904uv.

The triple is unbalanced whenever u+v > 0. Use (1,1,3) at order
8 and (1,3,4) against the exceptional four-leg optimum at order 11.
Lean checks these comparisons in unbalanced_over_four, second_at_eight
and second_over_exception. The global deduction uses the preceding
classification and matrix feasibility arguments. The Python audit
checks both strict gaps around second place through order 32 and
reevaluates the second score against the four-leg bound through 500.

## Exact concentration loss for five or more legs

Let F be the signed reduced thick score with singleton bodies and clique
feet. Write X = sum(m_i - 1). For any ordering of k >= 5 positive feet,
start with carrier j = m_1. At step i replace (j,m_i) by (j+m_i-1,1).
The context C_i consists of i-2 singletons and the untouched suffix.
The transfer identity telescopes to

    ray(k,1+X) - F(m) = sum_i (j_before_i-1)(m_i-1)(-slope(C_i)).

Each context has k-2 >= 3 entries, so every weight is strictly positive.
The first time a second nonsingleton appears, both factors are positive.
Thus the unique maximizing multiset has all surplus on one foot, even
when the best signed score is negative. Clipping at zero can lose this
uniqueness. For exactly two nonsingletons with excesses u,v the loss is
precisely -uv times the slope of k-2 singletons.

Spider.lean proves the identity, sign and equality criterion in telescope,
loss_sign and global_ray. The proof allows any number of already processed
singletons and uses permutation invariance to move each new singleton to
the end. It does not require feasibility along the path. The separate
matrix feasibility argument remains on paper. In thick_exchange.py,
verify_loss compares three orderings against full signed matrix values
for 525 partitions with k from 5 through 12 and X from 0 through 8.

## Fixed-leg runner-up and the range of uniqueness

Fix k >= 5 and surplus X = n-2k >= 2. Write A+B X for the reduced
signed maximum and C for minus the slope at k-2 singleton feet.
The unique second multiset and its reduced signed score are

    (1 repeated k-2 times, 2, X),    A+B X-C(X-1).

Indeed, every competitor off the winning ray has two enlarged feet.
Place them first and last, reserving the last foot b while the first
absorbs the intervening surplus. Each absorption of positive surplus
strictly increases the score. With enlarged sizes a,b left, the gain
from replacing them by 2,X is C(a-2)(b-2), zero exactly when one
already has size two. A final transfer to 1,X+1 gains C(X-1).
Thus the gap in the original score includes a factor of 5^X.
For X below two there is only one multiset.

Spider.lean proves the reserved-foot bound in reserve and the sharp
inequality and strictly positive gap in second_fixed, with the two
enlarged feet placed at the ends. The strictness classification above
and the following feasibility argument are on paper.

| k | C | surplus with positive second score | corresponding orders |
|---|---:|---|---|
| 5 | 423864 | all X >= 2 | n >= 12 |
| 6 | 32388592 | all X >= 2 | n >= 14 |
| 7 | 1589967688 | 2 through 19 | 16 through 33 |
| 8 | 66948390336 | 2 through 6 | 18 through 22 |
| 9 | 2602946852696 | 2 | 20 |
| 10 | 96323309309456 | none | none |

For B < C the last possible integer surplus is floor((A+C-1)/(C-B)).
For B >= C positivity follows from A,C > 0. To see sufficiency,
start at the feasible winning ray and continuously transfer one unit
to a singleton. At distance t in [0,1] the loss is C t(X-t), at most
C(X-1). Hence a positive endpoint keeps the determinant positive
throughout, preserving positive definiteness by the same continuity
argument as above. Beyond each cutoff, whenever a positive winner
exists it is the only feasible multiset with positive score.

In thick_exchange.py, verify_second checks the integer thresholds and
tests the proposed feet by insertion through surplus 100. The signed
matrix audit checks the sharp bound and equality even for negative
scores. The order-32 partition audit also checks the clipped ranking.

## Sharp bounds with a prescribed number of enlarged feet

For k >= 5 and surplus X >= 1, prescribe exactly r feet larger than
one, where 1 <= r <= min(k,X). The unique maximizing multiset for the
reduced signed score is

    (1 repeated k-r times, 2 repeated r-1 times, X-r+2).

In Spider.lean, fixed_active allows any frozen positive tail. Put the
singleton feet there and use reorder to place a largest movable foot
j first. Reducing another movable foot i to two and adding i-2 to j
gains (i-2)(j-2) times minus the slope of the remaining context.
That slope is strictly negative. The carrier stays largest, so equality
requires every other movable foot to be two. This also proves uniqueness
within each class when the signed maximum is nonpositive.

Write M_r(X) for this maximum at fixed k. For r >= 2 put C_r equal to
minus the slope with r-2 twos and k-r ones. Transferring one more unit
from a two to the carrier gives

    M_(r-1)(X) - M_r(X) = (X-r+1) C_r > 0.

Thus the same bound is sharp under **at least** r enlarged feet.
The adjacent gaps sum to the exact loss from the winning ray. Moreover
M_r is affine in X by linearity in the carrier. For base a = M_r(r)
and slope b = M_r(r+1)-a, the last positive surplus when a > 0 and
b < 0 is r + floor((a-1)/(-b)).

Each entry below is the last positive X starting at X = r. A dash
means no positive score and blank cells have r > k.

| k \ r | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| 5 | all | all | all | all | all | | | | | |
| 6 | all | all | 133 | 37 | 21 | 15 | | | | |
| 7 | 38 | 19 | 12 | 9 | 8 | 7 | - | | | |
| 8 | 8 | 6 | 5 | 4 | - | - | - | - | | |
| 9 | 2 | 2 | - | - | - | - | - | - | - | |
| 10 | - | - | - | - | - | - | - | - | - | - |

Positive endpoints are feasible by induction from the winning ray.
On the move from class r-1 to r, the continuous loss at distance t
is C_r t(X-r+2-t), increasing on [0,1]. Positivity therefore persists
along the entire move, so the continuity argument above applies at
each stage. The continuity argument remains outside Lean.

### A scalar test for the sign

For feet m_i put a_i = 25 + 4 m_i, d = product a_i and
t = sum_i m_i product_{j != i} a_j. These are the d and t fields
by the merge recurrence. In Spider.lean, collapse proves by induction
that 5e = kd + t, r = 5t and w = kt (here r denotes the state field).
Substitution in 4D - N gives compact_score,

    5 signed = (20 + 3k)d - (15k - 8)t.

For positive feet the sign therefore depends only on whether
sum_i m_i / (25 + 4 m_i) lies below, at or above (20 + 3k)/(15k - 8).
In particular, increasing any foot strictly decreases signed/d.
Once a multiset has nonpositive score, every coordinatewise enlargement
also has nonpositive score, even if the number of active feet changes.

For the table, carrier_affine proves exact interpolation in y = X-r.
checked_limits verifies all 45 entries by kernel reduction. For a finite
positive cutoff it checks the slope and the signs at the cutoff and its
successor. For an empty or unbounded range it checks the initial value
and slope. active_cutoff extends these checks to every integer X >= r
using the zero-based column index i = r-1.

The active_feet.py check compares the scalar formula with full matrix
determinants on both affine samples, at finite positive boundaries and
their successors, and on all 1,456 partitions with 5 <= k <= 10 and
1 <= X <= 12. It also checks uniqueness on these partitions and tests
insertion through each finite boundary and through 150 for unbounded cases.

## Direct feasibility for thick spiders with uniform clique bodies

This removes the continuity step for all the singleton-body clique-foot
cutoffs above. More generally let each body be a clique of size b and
allow unrelated foot matrices B_i = 6I + A_i > 0. Write c_i = det B_i,
f_i = c_i 1' B_i^(-1) 1. Use (p,H) = (1,1) for B itself and (4,3)
for Q = B - J/4, so p det Q gives D or the signed score respectively.

    a = 5,   L = pa + bHk,   C = aL - H(a+b)^2
    u_i = a c_i - b f_i
    d = product u_i,   t = sum_i f_i product_{j != i} u_j
    p det Q = 5^((b-1)k) (Ld-Ct)/a.

When C >= 0, Q is positive definite exactly when every u_i > 0
and Ld-Ct > 0. In particular for b = 1, k >= 3 and clique feet,
u_i = 5^(m_i-1)(25+4m_i) is automatic. Positive signed score alone
then proves Q > 0 and hence B > 0, at any order.

To derive this, let x_i and z_i be the weight sums in body and foot i,
with totals X and Z. Body contrasts contribute 5 times their squared
norm. Besides the original foot forms the remaining form is

    sum_i (a x_i^2/b - 2 x_i z_i) + H/p (X+Z)^2 - Z^2.

Put y_i = a x_i - b z_i and Y = sum y_i. Completing squares gives

    - b/a sum z_i^2 - C/(aL) Z^2
    + sum (y_i-Y/k)^2/(ab)
    + (L Y + bH(a+b) Z)^2/(p a^2 b k L).

Both squares can vanish together for any fixed feet. Thus eliminating
the bodies gives diag(B_i - b J_i/a) minus C J/(aL). The body block
has determinant 5^(bk-1) L/p. Each diagonal foot block has determinant
u_i/a and, when invertible, response a f_i/u_i. The determinant lemma
now gives the displayed formula, extending to zero pivots by polynomial
identity (vary the foot diagonals). For C >= 0 positivity requires each
diagonal block positive, equivalent by rank one to u_i > 0. The final
rank-one subtraction then preserves positivity exactly at positive
margin. No sign criterion is claimed here for C < 0.

ThickSchur.lean proves the local and mean square identities after
clearing denominators, and the variance inequality by list induction.
For successive foot elimination divide the remaining scalar form by a.
With V = Ld-Ct and current cost C d, the next foot contributes
u x^2/f against penalty (C d/V)(x+y)^2 where y totals later feet.
The foot_square and next_margin identities give the new penalty
coefficient C d u/(uV-Cdf). prefix_pos propagates strict positivity
backwards for C > 0. The matrix reductions are paper arguments.

The exact Bareiss checks include 20 singular matrices among 461 cases.
For b = 3 and three independent feet of sizes 11,11,1, B has positive
determinant but is indefinite. Both large feet violate the local test.

## Unequal clique bodies and the missing negative-cost case

Keep the previous notation but give body i its own size b_i. The following
test uses five integers and a count, with no pivot divisions. It also
covers uniform bodies for either sign of C. Put

    n = sum b_i,    L = pa + Hn,    w_i = a+b_i,    u_i = a c_i-b_i f_i.

After body contrasts are removed, set y_i = a x_i - b_i z_i as before.
The terms to minimize over y, writing R = sum w_i z_i, are

    sum y_i^2/(a b_i) + H (sum y_i + R)^2/(p a^2).

The minimizer y_i = -H b_i R/L gives H R^2/(aL). At fixed foot
sum z_i the minimum foot energy is c_i z_i^2/f_i by constrained
minimization. Thus a times the remaining minimum has matrix

    S = P - a J,    P = diag(u_i/f_i) + (H/L) w w'.

All eliminated directions are positive. The body determinant is
a^(n-1) L/p. In each foot use the first m_i-1 coordinates and its
sum as coordinates (unit absolute Jacobian). The zero-sum block
has determinant f_i since its scalar Schur complement is c_i/f_i.
Consequently p det Q = a^(n-1-k) L (product f_i) det S.

Start (d,A,M,W,E) at (1,0,0,0,0). For each leg update simultaneously

    d' = u d,           A' = u A + f d,
    M' = u M + f w d,   W' = u W + f w^2 d,
    E' = u E + f (W - 2w M + w^2 A).

Here d is the product of pivots u. The three moments replace one
factor u_i by f_i times 1, w_i or w_i^2 respectively and sum over i.
E replaces two factors by f_i f_j (w_i-w_j)^2 over unordered pairs.
Expanding by principal minors of the rank-two update gives

    U = Ld + H W             = L (product f_i) det P,
    V = U - a (L A + H E)    = L (product f_i) det S.

Indeed the two-index minor of the update is -aH(w_i-w_j)^2/L
and all larger minors vanish. This includes singular diagonal parts.

**Q is positive definite iff at most one u_i is nonpositive and
both U and V are strictly positive.** Two bad entries obstruct P
on the vector (w_j,-w_i) supported there. Otherwise order the
possible exception last. All proper leading blocks of P are positive
definite by diagonal positivity, so U settles the last pivot.
Now subtracting a J from positive P leaves a positive form on the
zero-sum hyperplane, so V settles the final direction. Necessity
follows from P = S + a J.

For equal b the pair term vanishes and V is the previous margin.
When C < 0 the same argument applied directly to S (a positive
rank-one addition to the diagonal) even allows dropping U.
For an unequal example take two singleton body/foot pairs and
a third body of size 7 with five independent foot vertices.
Its u is -6480, yet Q at p = 4 is positive definite with
4 det Q = 2069469000000.

ThickRankTwo.lean proves dE = AW - M^2, the resulting score identity,
positivity on good tails, the exceptional pivot comparison, the
two-entry obstruction and uniform specialization. The matrix
arguments remain on paper. The 330 exact full-matrix comparisons
include 36 singular cases, 72 positive determinants failing positivity,
and 24 and 36 positive definite cases with a zero and a negative
pivot respectively.

## Unequal thick spiders with clique-union feet at order 23

Keep L fixed at the final body order throughout a partial calculation.
Write U', V' for the values after adjoining one leg (u,f,w). Then

    V U' - V' U = a f (U - H w M)^2.

Expand both updates and substitute dE = AW - M^2. Thus V/U decreases
weakly when both denominators are positive, with equality for positive
a,f precisely when U = H w M. Process positive pivots first and the
possible exception last. For a feasible completion every U is positive
by positive_tail and the final test. Hence every partial V must be
positive, giving an early rejection rule even for a zero final pivot.
ThickRankTwo.ratio_gap and prefix_positive prove the single-step
identity and implication. Changing L between steps would invalidate
this deduction.

For p = 4 the exhaustive scan uses the final test directly. Each leg
has a nonempty clique body and a nonempty disjoint union of cliques
as its foot. Enumerate multisets of at least three legs by increasing
type index, allowing repetitions. If P(j) counts integer partitions,
there are C(s) = sum_{1 <= j < s} P(j) types of order s. Summing
coefficients of x^23 y^k for k >= 3 in

    product_{s=2..23} (1 - y x^s)^(-C(s))

independently checks the total of 2,171,358 descriptions up to leg
permutation. Of 1,289,326 positive definite descriptions, 72,975 have
one nonpositive pivot. The largest feasible values of 4 det Q are

| Legs | Maximum |
| ---: | ---: |
| 3 | 308646392822265625 |
| 4 | 239933227539062500 |
| 5 | 198309483642578125 |
| 6 | 151816761523437500 |
| 7 | 112370650283203125 |
| 8 | 78796594240000000 |
| 9 | 35462718138400000 |

Ten and eleven legs are infeasible. Three singleton bodies with
single-clique feet of orders 6,7,7 attain the overall maximum, below
662671875^2. Full integer elimination checks a maximizer in each row.
This computational exclusion is specific to the stated foot family
and remains outside Lean.

## Order 23 exclusion with arbitrary graphs inside the feet

The preceding maximum needs a foot catalogue. The determinant exclusion
itself extends to **every simple graph within each nonempty foot**.
Keep the clique body, complete adjacency to other bodies, missing own
body and no edges between feet. Assume Q positive definite, p = 4.
Let n count body vertices, k legs, m = 23-n and L = 20+3n.

Stop the unequal-body minimization before minimizing within each foot.
With z the vector of foot sums, the Schur complement B has quadratic form

    sum_i v_i' (6I + A_i) v_i - sum_i b_i z_i²/5
        - (sum_i z_i)² + 3(w'z)²/(5L).

Thus 4 det Q = 5^(n-1) L det B. Within foot i the shift subtracted
from every entry is r(w) = w(L-3w)/(5L), w = 5+b_i. By concavity
the smallest possible shift occurs at 6 or 6+n-k. Write d for 6 minus
this minimum. Hadamard gives det B <= d^m. This alone suffices except
when k = 3 and n is 3, 4 or 5.

For those cases let F be the Frobenius norm of X = B/d - I.
Within a foot the off-diagonal magnitudes of B are at least
min(r,1-r). Across feet they are |1-3wv/(5L)|, with w+v <= n+9
because the third body is nonempty. Substitution gives these lower
bounds in hundredths. The count s of ordered within-foot pairs is
minimized by balanced sizes, since moving one vertex from a larger
size to a smaller one decreases the count whenever they differ by two
or more.

| n | minimum s | within i | across j | lower bound t on F |
|---|---|---|---|---|
| 3 | 114 | 45 | 25 | 1 |
| 4 | 102 | 47 | 21 | 1 |
| 5 | 96 | 41 | 16 | 3/4 |

Indeed 10000 d² F² >= s i² + (m(m-1)-s) j² >= 10000 d² t².
Every eigenvalue x of X lies in (-1,F] and their sum is nonpositive.
The integral inequality in Shifted determinant therefore gives

    log(det B / d^m) <= -F²/(2+4F/3) <= -t²/(2+4t/3).

The last fraction increases in magnitude by differentiation.
Using exp(y) >= 1+y divides the diagonal bound by 13/10 or 19/16.
Over all 90 pairs the largest resulting upper bound has integer part
429027177060298351 at (n,k) = (6,3), strictly below 662671875².
This bounds the whole family without determining its exact optimizer.

ThickArbitrary.exceptional checks the three energy comparisons and
exclude proves the threshold implication given the scaled upper bound.
The Schur reduction, entry bounds and real spectral argument remain
on paper. The Python check uses exact fractions and enumerates the
admissible individual weights and weight pairs for the exceptional rows.

## A necessary condition on every maximal clique at order 23

Let A be any simple graph adjacency matrix of order 23 and suppose
Q = 6I + A - J/4 is positive definite. If 4 det Q >= 662671875²,
**every maximal clique of size at least three has an outside vertex
with at most one neighbor in the clique**. In particular this excludes
a triangle that gives every outside vertex at least two neighbors,
since extending it to a maximal clique preserves that property.

For the contrapositive take a maximal clique of size n >= 3 with
every outside vertex adjacent to at least two clique vertices. Its
m = 23-n outside vertices have missing sets S_i in the clique of
sizes 1 <= a_i <= n-2 by maximality. This includes all the preceding
thick spiders. Missing sets may now overlap arbitrarily and **all**
edges outside the clique are free.

Write L = 20+3n and s = 5L. The clique block 5I+3J/4 has inverse
(I-3J/L)/5 and the coupling column for i is 3u/4 minus the indicator
of S_i. Thus its positive definite Schur complement B satisfies

    4 det Q = 5^(n-1) L det B,
    s B_ij = s (6I + A_out)_ij - R_ij,
    R_ij = s + L |S_i intersect S_j| - 3(5+a_i)(5+a_j).

The diagonal shift exceeds or equals 11(n+3) since the difference
is (n-2-a_i)(4+3a_i). Hence s B_ii <= d = 6s-11(n+3).
Hadamard alone suffices for n >= 6, including the empty complement.

For n = 3,4,5 the possible intersection sizes give 0 <= R_ij <= U
as tabulated below. Put H = sum a_i. Counting ordered intersections
including the diagonal gives the sum of squares of the n incidence
counts, at least H²/n. Consequently

    sum_{i != j} R_ij >= s m² + L H²/n - 3(5m+H)² - m U >= Z.

The second inequality checks integer H from 0 through m(n-2).
For either outside adjacency bit, |s B_ij| >= min(U,s-U) R_ij/U
off the diagonal. Cauchy on the m(m-1) entries now gives

    ||s B/d - I||_F >= min(U,s-U) Z / (U d sqrt(m(m-1))) >= t.

| n | U | Z | t |
|---|---|---|---|
| 3 | 66 | 17346 | 1 |
| 4 | 84 | 14649 | 4/5 |
| 5 | 102 | 13068 | 1/2 |

Apply the preceding trace and logarithm argument to s B/d - I.
Divide 5^(n-1) L (d/s)^m by 1 + 3t²/(6+4t) in these three rows.
The largest upper bound still occurs at n = 6 with integer part
429027177060298351, below the target.

CliqueCover.lean checks the diagonal identity's inequality, intersection
bounds, distance estimate, aggregate inequality conditional on Cauchy,
norm threshold arithmetic and final comparison conditional on the
determinant estimate. The matrix, counting and real analysis steps
remain on paper. The Python test also solves the clique block equations
over exact fractions for every pair of allowed sets in the three rows.


## Clique number at most 13 and restrictions on outside degrees

Keep the order 23 hypotheses above, including positive definiteness
and the determinant threshold. For any maximal clique of size n let
z, o, p count the outside vertices with zero, one, and at least two
neighbors in it. Then **n <= 13**, with these simultaneous lower bounds.

| n | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|----|----|----|----|
| z+o | 1 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| z | 0 | 0 | 0 | 1 | 3 | 5 | 6 | 8 |

In particular a 13-clique has at most 13 edges to its complement.
These are necessary conditions only.

Use the same L, s, B and R as above. Put r = 5(n+5), D = 6s-r.
For clique neighbor counts k,l and common count h, expansion gives

    R_ij = r - 5(k+l) - 3kl + Lh.

On the diagonal this is (5+n-k)(5+3k). For k >= j with j in
{0,1,2}, concavity puts the minimum at j or n-1 by maximality.
For n >= 6 the value at j is no larger. Thus the product of the
diagonals of sB is at most

    P = D^z (6s-8(n+4))^o (6s-11(n+3))^p.

For n >= 15 even replacing P by D^(23-n) gives
5^(n-1) L P / s^(23-n) below target by Hadamard's inequality.

For 6 <= n <= 14 normalize B by diagonal congruence to unit diagonal
and subtract I to obtain X. Write F for its Frobenius norm. Each
off-diagonal magnitude is at least |s B_ij|/D. For pairs of types
00, 01, 11, 0p the distances of R_ij to either 0 or s are at least
r, r-5, r-13, 30 respectively. In the last case k=0 and l <= n-1.
Ignoring all other pairs gives

    D² F² >= E = z(z-1)r² + 2zo(r-5)² + o(o-1)(r-13)² + 1800zp.

The normalization matters in the closest case. X has trace zero,
so for any eigenvalue x, Cauchy on the other m-1 eigenvalues gives
x² <= (m-1)(F²-x²), where m = 23-n. Thus x <= cF with c = 19/20
for n >= 13 and c = 1 otherwise. Integrating u/(1+ux) from 0 to 1
and applying Jensen with density 2u gives

    x - log(1+x) >= x²/(2+4x/3) >= x²/(2+4cF/3).

Set t = floor(10000 sqrt(E)/D)/10000 and y = 3t²/(6+4ct).
Summing and using monotonicity in F gives det(I+X) <= exp(-y).
Keeping the quadratic term in the exponential now yields

    4 det Q <= 5^(n-1) L P / (s^m (1+y+y²/2)).

Checking all z,o with z+o <= m gives the table. At n=14 the largest
ratio to target is about 0.9994421, rounded up, at z=9. Every clique
extends to a maximal one, so the size exclusion holds for all cliques.

CliqueProfile.lean proves the local scalar bounds, rounded norm
inequality and integer comparisons conditional on the displayed
determinant estimates. The matrix and logarithm arguments remain
on paper. clique_profile.py independently checks the unexpanded
shifts and computes the profile minima by exact rational arithmetic.

## Clique number at most 12 by a cubic trace estimate

Under the same hypotheses on Q, **every clique has size at most 12**.
By the preceding profile it suffices to exclude a maximal 13-clique
with 8 <= z <= 10. Work with the scaled Schur complement M = 295 B.
Its principal block C on the z zero-neighbor vertices has diagonal
d = 1680 and off-diagonal entries -90 or 205. Write C = d I + W.

For x > -1 the polynomial x - x^2/2 + x^3/3 majorizes log(1+x).
The difference vanishes at zero and has derivative x^3/(1+x).
Apply this to the eigenvalues of W/d. If S sums squared entries over
unordered pairs and P sums products around unordered triples, then

    log(det C / d^z) <= -S/d^2 + 2P/d^3.

Crucially, adding edges cannot improve this bound over the empty
graph. For each triple of entries a,b,c in {-90,205}, direct checking
by number of positive entries gives

    16(abc + 90^3) <= d(a^2+b^2+c^2 - 3*90^2).

Each pair occurs z-2 <= 8 times and its squared excess is nonnegative.
Summing therefore gives d S - 2P >= d binom(z,2) 90^2 + 2 binom(z,3) 90^3.
With x = 90/d and y = binom(z,2) x^2 + 2 binom(z,3) x^3 we obtain

    det C <= d^z / (1+y+y^2/2).

Eliminate C before applying Hadamard to the remaining 10-z vertices.
A vertex with k >= 2 clique neighbors already has diagonal at most
1770-176 = 1594. At k = 1 its diagonal is 1634 and its coupling
vector v to C has entries -85 or 210. The largest eigenvalue of C
is at most its maximum absolute row sum, bounded by 1680+9*205 = 3525.
Thus v' C^(-1) v >= 8*85^2/3525 > 16. Every remaining diagonal after
elimination is at most 1618, regardless of the remaining edges.

    4 det Q <= 5^12 * 59 * d^z * 1618^(10-z) / (295^10 * (1+y+y^2/2)).

For z = 8,9,10 the ratios to target are below 0.990357, 0.996533,
0.997582 respectively. CliqueProfile.lean checks the triple inequality,
the scalar consequence of summation, the diagonal correction implication
and the final comparisons combined with the previous profile. The trace,
counting and Schur arguments are on paper. tests/clique_profile.py
checks the bounds with exact fractions and a separate row sum for each z.

## Local checks

    python -B tests/clique_profile.py
    lean -j1 -DwarningAsError=true Hadamard/Bounds/CliqueProfile.lean

    python -B tests/clique_cover.py
    lean -j1 -DwarningAsError=true Hadamard/Bounds/CliqueCover.lean

    python -B tests/thick_arbitrary.py
    lean -j1 -DwarningAsError=true Hadamard/Bounds/ThickArbitrary.lean

    python -B tests/thick_partitions.py

    lean -j1 -DwarningAsError=true Hadamard/Bounds/ThickRankTwo.lean
    python -B tests/thick_rank_two.py

    lean -j1 -DwarningAsError=true Hadamard/Bounds/ThickSchur.lean
    python -B tests/thick_schur.py

    python -B tests/active_feet.py

    python -B tests/thick_exchange.py

    lean -j1 -DwarningAsError=true Hadamard/Bounds/Spider.lean
    python -B tests/spiders.py

    python -B tests/rings.py  # x86-64 Clang or GCC with __int128

    python -B tests/paths.py  # 64-bit Clang or GCC with __int128

    lean -j1 -DwarningAsError=true Hadamard/Bounds/ModulePath.lean
    python -B tests/path_six.py

    lean -j1 -DwarningAsError=true Hadamard/Bounds/Roof.lean
    python -B tests/roof_modules.py

    lean -j1 -DwarningAsError=true Hadamard/Bounds/Pentagon.lean
    python -B tests/cycle_modules.py
    python -B tests/path_five.py

    python -B tests/path_modules.py

    python -B tests/cographs.py

    lean -j1 -DwarningAsError=true Hadamard/Bounds/ForestEnvelope.lean
    python -B tests/forest_envelope.py

    lean -j1 -DwarningAsError=true Hadamard/Bounds/PendantExchange.lean
    python -B tests/pendant_exchange.py
    lean -j1 -DwarningAsError=true Hadamard/Bounds/ThreeRoots.lean
    python -B tests/three_roots.py  # requires NumPy

    lean -j1 -DwarningAsError=true Hadamard/Bounds/TwoRoots.lean
    python -B tests/two_roots.py  # requires NumPy

    python -B tests/cycle_hubs.py  # requires NumPy

Run from this directory with Lean 4.37.0-rc1 and Python 3.12.

    lean -j1 -DwarningAsError=true Hadamard/Bounds/RowCompression.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/MomentLoss.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/SpectralBudget.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/CliqueColumns.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/PathColumns.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/OverlapColumns.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/Windmill.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/Sunflower.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/Forest.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/Boundary.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/DoubleStar.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/Joins.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/Cycles.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/MultiCycles.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/Bridge.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/ConnectingPaths.lean
    python -B tests/double_hubs.py  # requires NumPy
    python -B tests/cycle_hubs.py  # requires NumPy
    python -B tests/connecting_paths.py  # requires NumPy
    python -B tests/bridge.py  # requires NumPy
    python -B tests/multi_cycles.py  # requires NumPy
    python -B tests/cycles.py  # requires NumPy
    python -B tests/joins.py  # requires NumPy
    python -B tests/double_star.py
    python -B tests/boundary.py
    python -B tests/order151.py
    lean -j1 -DwarningAsError=true Hadamard/Bounds/Components151.lean
    python -B tests/components151.py
    python -B tests/path_blocks.py
    python -B tests/forest.py
    python -B tests/separation.py
    python -B tests/defects.py
    python -B tests/optima.py
    python -B tests/fractional.py
    python -B tests/layouts.py
    python -B tests/triples.py
    python -B tests/sunflower.py
    python -B tests/windmill.py
    python -B tests/overlap.py
    python -B tests/cliques.py
    python -B tests/spectral_budget.py
    python -B tests/row_compression.py
    python -B tests/moment_loss.py

In row_compression.py the first three numerical columns after T describe independent row bounds.
The final column gives the largest t passing the shifted test.

## Two free pendant partitions by a monotone search

Consider a positive definite three-coordinate border as in TwoRoots.lean.
Let S be its score, L and R its two pendant costs, E the coefficient
of uv in TwoRoots.both. Restoring the two pendant determinant factors
for pairs (u,v) and (x,y) gives

    (S u - L v) x - (R u - E v) y = B x - P y.

Here the rank-one subtraction sizes are v/u and y/x. A positive
definite completion requires B > 0. Conversely a rank-one subtraction
from a positive definite matrix preserves positivity exactly when the
new determinant is positive (conjugate by the inverse square root).
Thus test B first and then the final score. If the original border
fails positivity no subtraction can repair it.

TwoRoots.correlation proves LR - SE is a square. In particular
S P = R B + (LR - SE) v, so P > 0 on feasible rows. For a later
left pair (w,z) with uz >= vw, writing D,Q for its base and price,

    B Q - D P = (LR - SE)(uz - vw) >= 0.

Consequently the ratio B/P decreases weakly. Infeasible rows form a
suffix since L > 0. The lower convex chains from pendant_exchange.py
suffice on both axes. Indeed, fixing either side of a positive solution
leaves a positive definite border before attaching the other side.
Its cost is positive by cost_pos, so a chord endpoint scores at least
as well and preserves positivity. Replace one side and then the other.

Start at the rightmost column and move left while the last edge
has B delta_x <= P delta_y. Increasing chord slopes imply every
edge to its right also fails to improve the score. The ratio inequality
keeps these edges rejected in all later rows. This finds the leftmost
row maximum, ties included, with at most rows + columns - 1 edge
comparisons in total. The integer steps are price_pos, ordered,
reject and next_edge. The chain certificates, matrix interpretation
and traversal are outside Lean.

For adjacent roots of sizes k,m and fixed tail pair (a,b), put
t = 4a-b. Use border diagonals 1+5/k, 1+5/m, t/a and all three
off-diagonals 1. Multiply its coefficients by k m a, leaving the
common factor 5^(k+m-2) outside. The leading two coordinates are
positive definite, so S > 0 tests the initial border. The scaled
square is (25a + km(a-t))^2 by TwoRoots.adjacent.

At order 23, tests/staircase.py agrees with direct shifted determinant
and response enumeration on all 54,344 groups. Fix k <= m, both
positive pendant totals (ordered when k=m), and a tail partition.
Count ordered pendant pairs even when both sizes and totals tie,
including four-block paths. Of 1,656,846 pairs, 1,406,109 lie in
groups whose maxima cannot beat the record. The search used 136,202
edge comparisons and the largest normalized score was
499234185791015625. This bounds groups only. Passing groups still
need individual square and realizability tests.

    lean -j1 -DwarningAsError=true Hadamard/Bounds/TwoRoots.lean
    python -B tests/staircase.py

### Adjacent roots with shared cliques

Take two adjacent clique roots of sizes k,m. Each remaining clique
joins the left root, the right root, both or neither, with no edges
between these cliques. Require each of the first three families to
be nonempty. Write their determinant/response pairs in that order
as (u,v), (x,y), (c,d), (a,b). Put w=c-d and f=3a-b.

In the shifted border, eliminating the shared cliques subtracts
(d/c) times the all-ones matrix. Before the private updates the
three coordinates therefore have matrix

    diag(5/k, 5/m, f/a) + (w/c) J.

The shared response can exceed one. Test D=25c+5(k+m)w and
S=Df+25wa for strict positivity. These are the scaled leading
two and three dimensional determinants. SharedRoots.pivot supplies
the first pivot by symmetry. Failure is permanent since each
private update subtracts a positive semidefinite matrix.

The left update uses direction (1,0,1) and weight v/u, the right
uses (0,1,1) and y/x. The normalized score is

    5^(k+m-2) ((Su-Lv)x - (Ru-Ev)y)
    L=(5c+mw)(5a+kf), R=(5c+kw)(5a+mf)
    E=5(k+m)ca+km(cf+wa).

SharedRoots.cleared proves the integer expansion. The cost_pos
and correlation proofs give positive costs and LR-SE=(25ca-kmwf)^2,
so the staircase argument applies unchanged. Each rank-one
subtraction from a positive definite matrix preserves positivity
exactly when its new determinant is positive, by conjugating the
old matrix to the identity. Thus check Su-Lv before the final score.

At order 23, order roots by size and break ties by private total,
retaining ordered partitions on ties. After the initial pivot tests
644,744 groups contain 8,757,946 descriptions. The staircase alone
discards 8,525,431. Direct leading-minor enumeration agrees on every
group maximum, including discarded groups. The peak normalized
score is 494666367187500000. Of 79,331 above-record descriptions,
51 have square scores. Rebuilding their Gram matrices verifies all
51 determinants. Block tests exclude 10 by missing profiles, 38
by intervals and 3 by modular inconsistency. This excludes a record
improvement in this family. Matrix reduction, enumeration and
realizability tests remain outside Lean.

    lean -j1 -DwarningAsError=true Hadamard/Bounds/SharedRoots.lean
    python -B tests/shared_roots.py

### Removing the root edge

Keep the same nonempty private and shared families. Set q=1 for
nonadjacent roots and q=0 to recover the previous case. Only the
two symmetric root cross entries change in the shifted border,
from w/c to p/c where p=w-qc. Expanding the leading minors gives

    D = 25c + 5(k+m)w + kmq(2w-qc)
    S = Df + (25-kmq^2)wa.

Again require D,S positive. When w is negative the correction to
D is nonpositive, so the earlier pivot argument still works.
The private update directions are unchanged. In the same bilinear
score replace the costs and mixed coefficient by

    B = 5c+mw
    L = B(5a+kf) - kmq^2 ca
    R = L with k,m exchanged
    E = 5(k+m)ca + km(cf+(w-2qc)a).

The subtraction in L makes its sign less immediate. Two identities
give both strict positivity and the monotonicity needed for the
staircase search.

    D L = k B S + a(5B+kmqp)^2
    L R - S E = (25ca-kmp(f-qa))^2.

SharedRoots.lean proves the expansion and both identities over
integers, with q nonnegative for the pivot and cost arguments.
The first identity also applies to R by symmetry.

At order 23 with q=1, 605,375 groups pass the initial tests.
The staircase discards 8,213,440 of 8,614,630 descriptions.
Direct leading-minor enumeration agrees on every group maximum.
The peak normalized score is 496967926025390625. Among 148,004
above-record descriptions, 122 have square scores. Rebuilding the
Gram matrices confirms each determinant. Missing profiles exclude
17, interval tests exclude 86 and modular inconsistency excludes
19. Thus neither choice of root adjacency allows an improvement
within this family. The enumeration and exclusions are computational
checks outside Lean. The commands above now cover both cases.

## A sunflower common to two roots

Keep both private families nonempty. In the shared family distinguish
a hub clique of size h and at least two petal cliques. Join the hub
to every petal. All these vertices still meet both roots, as do the
remaining shared cliques. The isolated tail is separate.

Write (P,Q) for the determinant and all-ones adjugate sum of the
disjoint petals, (A,B) for the remaining shared cliques, H = 5^(h-1).
The hub Schur pivot requires 5P+h(P-Q)>0, the filter in forest.flowers.
Starting from the disconnected shared pair (c,d), inserting the edges
changes it to

    (c - A t, d - (2A+B)t),    t = h H Q > 0.

Indeed the flower alone has pair
H (5P+h(P-Q), hP+(5-h)Q). Combine this with (A,B) by the product
rule for the adjugate sum. In coordinates (c,w) with w=c-d the
direction is therefore (-A,A+B). For fixed roots, private families
and tail, let F be the bilinear score evaluated as a function of
these two coordinates, before the root contrast factor. Then

    F(joined) - F(disconnected) = t F(-A,A+B).

SharedRoots.join_hub, join_gain and join_improves formalize the
algebra and strict comparison over integers. The direction can be
evaluated even though its first coordinate is negative. It determines
the sign for every choice of hub and petals. This comparison alone
does not certify positive definiteness of either endpoint.

The Python audit compares the two pair formulas through size 19,
the maximum after reserving two roots and two private vertices.
It then checks every staircase maximum by direct leading minors and
rebuilds every above-record square candidate with the hub edges.

From tests/ run python -B shared_roots.py. Counts are descriptions,
with no claim of uniqueness up to graph isomorphism.

    root edge     groups       pairs     skipped    above   squares       peak
    present      3952565    26741182    26709678    13005      3    484529422851562500
    absent       3415170    25210945    25180162    11768      5    483414565429687500

One adjacent case lacks a profile. Interval bounds exclude the
other seven square cases. Thus this extension gives no improvement
at order 23. The enumeration and exclusions remain computational.


## A shared four-clique path at order 23

Keep both private families nonempty. In the shared family replace
four cliques of sizes a,b,c,d by their path, joining consecutive
cliques completely. Other shared cliques remain disjoint from this
path. Reversal gives the same graph, so retain the lexicographically
smaller orientation, including ties.

Write H = 5^(a+b+c+d-4). After dividing out H the path pair is

    h = 25(5+a+b)(5+c+d) - bc(5+a)(5+d)
    e = 25((a+b)(5+c+d)+(c+d)(5+a+b)) - bc(50+5a+5d+2ad).

SharedRoots.path_expansion proves these polynomials from the four
clique steps of the path recurrence. The first two quotient minors
are 5+a and 5(5+a+b). For the third minor T one has

    T = 25(5+a+b) + c(25+5a-ab)
    h = (5+d)T - 5dc(5+a+b).

Thus h > 0 forces T > 0 (path_prefix). The quotient is similar by
positive diagonal scaling to the symmetric restriction to block
constants. All remaining contrast eigenvalues equal 5. This explains
why a single sign test suffices for the path before adding the roots.
A nonpositive path cannot be repaired by subtracting the all-ones
term in the Gram matrix.

Swapping b,c decreases Hh by L = 25H(b-c)(d-a) and He by 2L,
where both differences are signed. With residual shared pair (A,B)
the change in (C,W) is L(-A,A+B). In particular when a < d and
b > c the very same test F(-A,A+B) > 0 that favors joining a hub
favors this swap (path_swap and path_swap_improves). A tie of either
size pair makes the score invariant. Both orders are still searched
because the comparison alone cannot preserve square candidacy.

Run python -B shared_path.py from tests/. For every retained module
through size 19 the script checks both entries by independent quotient
determinants with and without a size-weighted border. The shared_roots
audit also checks each staircase maximum against direct leading minors.

    root edge     groups      pairs     skipped    above  squares       peak
    present      1724542   10629333    10626103     1704     0    472100483056640625
    absent       1554011   10203596    10201490     1050     0    468685716064453125

These are computational counts of descriptions. None of the 2754
above-record scores is square, excluding improvement in this family
without any row-profile tests.

## Complete joins inside the shared family at order 23

Keep both private families nonempty. Inside the shared family take a
complete join of at least two parts, each a disjoint union of at least
two nonempty cliques. Allow a universal clique in this component and
arbitrary other disjoint shared cliques. Universality here is relative
to the component. This includes every clique blow-up of a four-cycle
by taking two cliques on each side. The complementary components
recover the nontrivial parts, since the complement of a disconnected
graph is connected. All singleton complementary components merge into
the universal clique. Sorting parts by size then partition therefore
loses no cases.

For each part let (a_i,b_i) be its determinant and response numerator
and put w_i = a_i-b_i. Include the universal clique as one more part
when present. For the join pair (H,E), Joins.expansion proves

    H-E = product_i w_i
    E   = sum_i b_i product_{j != i} w_j.

In particular a single zero w_i leaves precisely one term in E.
Joins.criterion proves, for arbitrary lists with positive b_i, that
all successive join determinants are positive iff H > 0 and at most
one w_i is nonpositive. This is an integer recurrence theorem. Its
matrix interpretation uses positive definite parts and the rank-one
Schur test for a binary join. To see the induction, adjoining (a,b)
to (h,e) gives determinant (a-b)h + b(h-e). A second nonpositive
factor makes this nonpositive if the previous join was feasible.
Conversely a list with no exceptions has positive determinant by
induction. With one exception already in the previous list, h-e is
nonpositive and a-b is positive, so positivity forces h > 0.

In tests/shared_joins.py the recursion stops extending a failed join
because it remains a principal submatrix. For a universal clique of
size u the new determinant divided by 5^u is H + u(H-E)/5.
Starting from H > 0, once this fails all larger u fail too.

Run python -B tests/shared_joins.py from the problem directory. The
leave-one-out formula checks all 680789 retained shared descriptions
through size 19. For the 2941 through size 11 the program also extracts
the shared block of (G+J)/4 and checks both entries by fraction-free
elimination with and without an all-ones border.

Joins.joined_perm and Joins.feasible_perm show that reordering parts
preserves the pair and feasibility. As a separate completeness check,
check_cores enumerates multisets by partitions of the total size with
no intermediate pruning. The final sign and exception test rejects
47582 joined components through size 19 and reproduces the retained
set exactly, before adding disjoint cliques.

    root edge     groups      pairs     skipped    above  squares       peak
    present     11101565   48278205    48273403     2496     0    472897743750000000
    absent      10409756   46809973    46806262     1782     5    470273343750000000

The staircase maximum agrees with direct leading-minor tests in every
group. All five above-record square descriptions fail audit_blocks.
One has no admissible profile, three violate a block moment interval,
and one fails the modular consistency test. Thus the computation
excludes an improvement in this family. Counts refer to descriptions,
not isomorphism classes. The finite search is outside Lean.

## Sharp extension capacity for a negative deficit

Let a feasible joined core have determinant H > 0 and deficit W < 0.
The largest number of vertices that can be joined to it in regular
parts (each a disjoint union of cliques with positive deficit) is

    floor((5H - 1)/(-W)).

Indeed, for a part of size m with pair (a,b), the response b/a is
the sum of j/(5+j) over its clique sizes j. Replacing every denominator
by 5+m gives b/a >= m/(5+m), hence 5b >= m(a-b). Write d = a-b.
After adding the part the new pair of determinant and deficit is
(dH+bW,dW). For any remaining size n,

    5(dH+bW) + ndW <= d(5H + (m+n)W).

Since d > 0, positivity propagates backwards. A single clique of size
N realizes the resulting test 5H+NW > 0 exactly (omit a positive
factor of 5^(N-1) for N positive). Zero deficit instead allows
arbitrarily many universal vertices.

For a negative core itself made of disjoint cliques, the sharp
uniform maximum is **929 added vertices**. Write s = sum j/(5+j).
The minimum s strictly above one is 187/186, from sizes (1,26).
Here is the finite reduction used by tests/join_capacity.py.

* Sort sizes increasingly and stop at the first strict crossing.
  A first size at least 6 allows replacement by (6,6), since
  one clique alone cannot cross.
* At a nonempty prefix of response t < 1, the first integer j
  giving a strict crossing is floor(5(1-t)/t)+1. Raise this to
  the previous size if necessary. Larger choices are dominated
  by that crossing. Recurse on every smaller allowed choice.
* At equality append the smallest allowed size. Each summand
  is at least 1/6, so seven entries suffice.

The 81 candidates certify the gap. At (1,26) the reduced determinant
is 186 and the deficit is -1, giving singularity at 930. This bounds
only vertices outside the exceptional part in the join. It imposes
no bound on disjoint components or on the size of that part.

Run python -B tests/join_capacity.py for the enumeration and a check
of residual capacity on 55124 negative-deficit joins through size 19.

Joins.priced_cliques, compression, cutoff and sharp formalize the
integer argument and witness using reduced pairs. The finite response
gap enumeration and matrix interpretation remain outside Lean.

## Sharp second capacity

Exclude exactly the core (1,26). The only discarded branches of the
frontier search that could depend on this exclusion are larger second
entries after 1, and strict extensions of the winner. The former are
bounded by (1,27), with capacity 479. The latter add at least 1/6 to
the response, giving capacity below 30. The remaining frontier has
maximum 629, attained at (2,13) since 2/7 + 13/18 = 127/126.
Thus 630 added vertices force the exceptional clique union (1,26).

## T = 159 forces t <= 1

At s=17 the spectral frontier gives t<=6. Summing d^2>=3d-2 over
integer degrees gives V>=56. At two distinguished endpoints use
d^2>=8d-16 instead, obtaining V>=28+5(d_i+d_j). Thus the sparse
charge from order151 applies with h=min(21,floor((V-28)/5)+2t).
The local triple inequality is checked through penalty six.

For C=6c apply Jensen to the eigenvalue and integration variables
separately on each eighth [j/8,(j+1)/8] of the log integral. Under
density 2v its mass is (2j+1)/64 and its conditional mean is
(3j^2+3j+1)/(12(2j+1)). The eigenvalue mean with square weights
is c/(2m). Multiply m/36 times each mass divided by one plus the
product of these means. This lower bound decreases with c.

tests/order159.py adds the inverse correction with an outward square
root and uses the ninth Taylor lower bound for exp(0.5083). Even the
correction alone excludes V>=500. Testing the largest allowed signed
triangle count down to zero suffices for exclusion since negative
counts increase loss. Only t=0 with V<=148 and t=1 with V<=124
survive these necessary conditions.

### Fourth moment correction and elimination of the exceptional edge

Write R >= sqrt(2m), A=C/(2m)=3c/m, and let lambda range over the
eigenvalues of K with weights lambda^2/(2m). Before averaging over
the integration variable z, expand 1/(1+x) around a=zA/6 with
x=z lambda/6. Beyond the tangent the exact remainder is

    (x-a)^2 / ((1+a)^2(1+x)).

The tangent averages to 1/(1+a), to which the previous eight-interval
bound applies. For c>=0 the remainder contributes at least

    ||K^2-AK||_F^2 / (5184 (1+R/6) (1+c/(2m))^2)

to the log loss, since the unnormalized integral uses z dz and
integral z^3 dz = 1/4. Negative c is excluded for t=1 already at
c=0. For t=0 retain the diagonal V and both orientations of every
induced path in the numerator. Indeed on nonedges K^2 counts common
neighbors and squared counts dominate counts.

For t=1 write u for the signed degree sum at the exceptional endpoints.
Their squared-row norms are their degrees plus two, so the diagonal
alone gives V+4u+8. Balance the other 21 degrees at sum 34-u for a
further necessary condition. For entry -1 a third vertex adjacent
to exactly one endpoint contributes excess two to C over V-38,
and one adjacent to both gives nonpositive excess. This costs at most
2(u+2). For entry 2 only common neighbors give positive excess, two
each, costing at most u-4. All ordinary triples have nonpositive excess.

order159.py leaves 85 profiles, all with entry -1. Erasing it gives
18 simple edges and squared degree sum V+2u+2. The triangle count
increases by the common neighbor count h, so induced paths number

    (V+2u-34)/2 - 3c - 3h <= 4.

signed159.py generates components from cliques and induced paths by
the same connected growth as components151.py. It retains adjacency
to restore every possible missing edge with sign -1. Across 232
placements surviving the profile tests, fraction-free elimination
on G gives maximum 7596428859378814156800000000000 below the squared
record. Nonpositive leading pivots exclude positive definiteness.
Thus any improvement at this total must have zero penalty.

### Closing T = 159

For t=0 the same correction with numerator V+2P (P induced paths)
and R=5831/1000 leaves 172 pairs with P<=16. Run tests/simple159.py.
The components151 scan with 17 edges gives 31378 component signatures
and 230909 distinct (V,P,normalized determinant) triples. Of these,
1099 exceed the squared record after normalization by 2^44. None is
a square by integer square root. A sign determinant is divisible by
2^22 by subtracting the first row from all others. This excludes the
remaining case and raises the necessary T to 167 under the preceding
Gram reduction. The new enumeration is in Python only.

## Four inward steps by a signed Rayleigh bound

This refines the preliminary five-step bound in Lemma 3 of Ali Uyar,
[Hadamard's Maximal Determinant Problem at Order 23](https://www.aliuyar.dev/papers/math/hadamard-maximal-determinant-order-23.pdf),
Sections 2.1-2.3. Use only the partition maximum of Lemma 1 from
that preprint. The full computer search there is separate.

Write P for the determinant of a positive definite relaxed Gram with
diagonal 23, entries 3 mod 4, P at least the squared sign record.
Let U,V be the respective relaxed maxima at sizes 23,21 retaining
the same diagonal. tests/inward_four.py computes both by partitions.
Delete the two endpoints of an exceptional entry z outside {-1,3}
to give H, determinant h, profiles x,y and inverse inner products
A,B,c of x with itself, y with itself and x with y. Then

    F=P/h=(23-A)(23-B)-(z-c)^2 > 399.

### Controlling odd vectors for large minors

We claim that when h>=.97V, any odd integer vector w of length 21
has w' H^(-1) w >= 21/54. The largest eigenvalue lambda is below
62 by AM-GM on the other twenty and monotonicity of
f(t)=t((483-t)/20)^20 above 23. This suffices for norm squared at
least 29. Otherwise w consists of signs. It suffices by Cauchy to
show w'Hw/21 < 54.

If not, switch H by w. The sum of ordered off-diagonal entries is
at least 21(54-23)=651. At most 220 positions cross opposite signs.
On the at least 200 same-sign positions z^2>=2z+3 by congruence,
and elsewhere z^2>=2z-1. Thus the off-diagonal squared sum is at
least 1682. In particular lambda>=54 by the Rayleigh quotient.

For i<=lambda<i+1 let m=(483-lambda)/20. The remaining eigenvalues
have squared deviations from m summing to at least

    W=21*23^2+1682-(i+1)^2-(482-i)^2/20.

For each relative deviation t the log loss t-log(1+t) is at least
t^2/(2+4t/3), by Jensen in the integral with density 2v. Since
t<=(i+1)/m-1 and m<=b=(483-i)/20, total loss is at least

    W/(2b^2+4b(i+1-b)/3).

For each integer i from 54 through 61 the script checks f(i)
divided by the fifth Taylor lower bound for the exponential of
this loss is below .97V. This contradicts the hypothesis.

### Uniform recurrence

For every h, lambda<70 by P<=23^2 f(lambda). Take w=(x+y)/2,
which is odd entrywise. Hence (A+B)/2+c=2w'H^(-1)w is at least
delta=3/5 always, and at least delta=7/9 for h>=.97V.

Put t=|c|. Since (A+B)/2>=t, F>399 forces t<3. Indeed for t>=5
the diagonal product is at most 18^2, and for 3<=t<=5 subtract
at least (5-t)^2 from (23-t)^2. Thus an inward step of four in
z increases F by 8(|z-c|-2) and preserves positivity. Write
q=|z-c|-5. For z<=-5 we have q>=c, and for z>=7 we have q>=2-c.
In either case (A+B)/2>=delta-q. Consequently

    F <= (23-delta+q)^2-(5+q)^2
      = (20-delta)^2-4 + 2(18-delta)(q+3).

Thus the next determinant is at least

    P + 4(P-((20-delta)^2-4)h)/(18-delta).

For small minors use delta=3/5 and replace h by .97V. This dominates
the formula at delta=7/9 and h=V throughout the record-to-U interval
by the two endpoint checks. The latter formula therefore works
uniformly. Five iterations exceed U, proving that at most four steps
are possible. This bound does not require any final-row enumeration.

### Exceptional entry profiles

Write D=(A+B)/2. For positive exceptions q=z-5-c, so D+q>=z-5.
For negative ones q=|z|-5+c gives D+q>=|z|-5+3/5.
Thus the same recurrence works with delta 2 for z>=7, 6 for
z>=11 and 23/5 for z<=-9, using h<=V directly in these cases.
The squaring step is valid since 23-delta+q>=23-D>0.

Choose the order of inward moves freely. An entry >=11 already
exceeds U after one move. An entry <=-9 allows a second move at
the same position, exceeding U by then. With only -5 and 7 left,
move all sevens first. Two sevens exclude any third exception,
and even one excludes a fourth. Thus the only four-exception
profile is four negative fives. Count unordered positions here.

Inward23.lean proves the five integer recurrence contradictions
conditional on the step inequalities and numerical bounds.
The spectral derivation and partition maxima remain outside Lean.
tests/inward_four.py also lists the surviving nonempty profiles,
using -9 and 11 to represent the two extreme ranges.

### Local restriction for four negative fives

At each exceptional pair, the odd vector w=(x+y)/2 has squared
norm at most 45. Indeed its squared norm is 21 modulo 8. At 53
or above, move this pair first and use D+c >= 106/L where L=62
for h>=.97V and L=70 otherwise. Use the corresponding minor cap
V or .97V for this first step. Even starting at 399V, three more
ordinary steps exceed U in both cases (four_row_constraint).
Thus at most three other columns have |x_i+y_i|>=6, and a column
with magnitude 10 consumes the entire excess budget of 24.

### Two disjoint exceptional pairs

In the four-exception case, if one pair has squared half-sum norm
45, every disjoint exceptional pair has squared norm at most 29.
Move the first pair, then the disjoint pair. The first move changes
neither row defining the second half-sum vector. A second norm of
at least 37 therefore permits successive deltas 90/L and 74/L,
choosing L=62 or 70 separately at each step according to the minor.
The next two ordinary steps exceed U in all four cases by
disjointExclusion. The same argument works for intersecting pairs
if the second squared norm is still at least 37 after the move.

The same rational check over all minor-cap choices excludes
three pairwise disjoint exceptional pairs of norms squared at
least 37 in this four-exception case. Thus the graph of such
pairs has matching number at most two. Moreover, if all four
pairs are disjoint and one squared norm is 45, some other
squared norm must equal 21. Otherwise the sorted lower bounds
(45,29,29,29) force the determinant above U. At that pair every
coordinate of the half-sum vector is a sign.

### Sharper large-minor cap

The exact inequality 61(422/20)^20 < .97V improves the large
minor eigenvalue bound to 61 by the same monotonicity argument.
Use delta=2n/61 at squared half-sum norm at least n in that case,
retaining delta=2n/70 and the .97V cap for small minors. For four
negative fives the patterns (45,29,29) and (37,37,29,29) of
successive lower bounds now both force the determinant above U.
For the shorter pattern use the ordinary final step. SharpStep
formalizes the resulting disjunction in Inward23.lean.

In particular if the four positions are disjoint, a norm squared
of 45 forces at least two of the other three vectors to consist
entirely of signs. Two norms squared at least 37 force at least
one of the remaining vectors to consist entirely of signs.

### Two large pairs force both remaining vectors to be signs

At h>=.971V use lambda<304/5 by the exact trace-product check
in record_threshold. Otherwise use h<=.971V and lambda<70.
For squared norm n the two deltas are 5n/152 and n/35. Starting
from the actual record squared, the three successive lower bounds
37,37,29 followed by an ordinary step exceed U in all eight cases
(twoLargeOneMedium in Lean). Thus among four disjoint exceptions
with two squared norms at least 37, both other half-sums must
have squared norm 21. This improves the preceding one-vector
conclusion. Disjointness ensures the norms survive earlier moves.

### A heavy pair forces signs at every disjoint exception

Improve the large-minor sign-vector Rayleigh bound from 54 to 50.
If the quotient reaches 50, the switched off-diagonal sum is at
least 567 and the squared sum is at least 2(567)+380=1514.
For h>=.97V the largest eigenvalue is below 61. Split [50,61)
into tenths [l,u) and use b=(483-l)/20. The variance lower bound
is max(0,21(23^2)+1514-u^2-(483-u)^2/20), since the subtracted
expression increases above 23. The same log-loss argument with
denominator 2b^2+4b(u-b)/3 gives h<.97V on all 110 intervals
by sign_bound. Thus delta=42/50 works for signs, and 58/61
suffices for all other odd vectors. The small-minor recurrence
dominates the new delta=21/25 recurrence at both endpoints and
therefore throughout the interval.

Apply the preceding record steps at 45 and 29, then two steps
at 21/25. All four cases exceed U (heavyForcesSigns in Lean).
Thus in a four-exception profile a pair of squared norm 45
forces every disjoint exceptional half-sum to consist of signs.
Only the first two pairs need be disjoint.

### No two disjoint large pairs in the four-exception case

For h>=.985V the sign-vector Rayleigh bound improves to 49.
The squared off-diagonal sum under the contrary assumption is
at least 42(49-23)+380=1472. Use the same nonnegative variance
bound on intervals of width .01 from 49 to 61. The fifth-order
log-loss certificate in two_large verifies all 1200 intervals.
This gives delta=6/7, also valid for nonsign odd vectors since
58/61>6/7. For h/V in [.97,.985), [.95,.97), and below .95
use respectively 21/25, 42/62 and 3/5 with the upper endpoint
as minor cap. The middle bound uses f(62)<.95V.

For squared norm at least 37 use delta=74/60 at h>=.995V by
f(60)<.995V. Below that use 74/61 down to .97V and 74/70
thereafter. For each of the two rules, every lower-minor case
dominates the first case by affine comparison at recordSq and U.
Two steps at 37/30 followed by two at 6/7 exceed U by noTwoLarge.
Thus any two exceptional pairs of squared norm at least 37 meet.
In particular the graph of these pairs lies in a star or triangle:
given edges ab,ac, any edge avoiding a has to be bc, after which
every edge must lie in the triangle.

### Every exceptional half-sum has squared norm at most 37

For h>=.995V, lambda<60. For a sign vector with Rayleigh
quotient at least 241/5, the off-diagonal squared sum is at
least 42(241/5-23)+380. Using this expression in the previous
variance proof on 1180 intervals of width .01 contradicts
h>=.995V (exclude_heavy). Thus delta=210/241 works in this
range by Cauchy, also for nonsign vectors since 58/60>210/241.
For smaller minors use the previous tiers, starting with 6/7
for .985V<=h<.995V. All dominate this new recurrence by the
two endpoint comparisons.

If any squared norm is at least 45, move that pair first.
Use delta=90/60 at the top tier, 90/61 down to .97V and 90/70
below it. Again the first recurrence works uniformly. Three
ordinary steps at 210/241 now exceed U (noHeavy in Lean).
Odd squares are one modulo eight, so only 21,29,37 remain.
No disjointness assumption is needed.

### The large pairs form a star with at most three edges

In the four-exception case a triangle of negative fives would
give a coordinate -5 in one half-sum and hence squared norm at
least 25+20=45. This rules out triangles even among all four
exceptions. Thus the pairs of squared norm 37 lie in a star.

For two such pairs ab and ac, the entry bc is ordinary. Move
ab first, changing -5 to -1. Only coordinate b of the half-sum
for ac changes. If bc=3, that coordinate goes from -1 to 1 and
the squared norm stays 37. The first two steps would then both
have delta 37/30, contradicting noTwoLarge. Consequently bc=-1,
the coordinate goes from -3 to -1 and the squared norm drops
to 29. For each fixed large edge the other large leaves thus
contribute nine each. There can be at most two of them because
21+8(3)>37. At equality with three large edges every other
coordinate has magnitude one, so in particular the two rows of
each large edge cannot share a positive entry outside the star.

### Weighted trace bound for nonsign half-sums

For n=w'w equal to 29 or 37, exactly k=(n-21)/8 coordinates
have magnitude three and all others magnitude one. Let D have
diagonal x on those k coordinates and y elsewhere. Use the
positive test matrix P=D-zww'. Its determinant is

    x^k y^(21-k) (1-z(9k/x+(21-k)/y)).

The final factor is positive, so conjugation by the inverse
square root of D proves positivity. Apply arithmetic-geometric
mean to the eigenvalues of the positive matrix H^(1/2) P H^(1/2).
If w'Hw >= nL, then

    21 (h det P)^(1/21) <= tr(PH) <= 23(kx+(21-k)y)-znL.

weighted_trace contradicts this inequality using rational powers
after raising to 21. For k=1 use (x,y,z)=(.064,.047,.00117)
and for k=2 use (.061,.046,.00093). The respective L bounds are
57.5 and 56.75 for h>=.995V, and 59 and 58.1 for h>=.95V.
Cauchy gives delta=2n/L. With the previous lambda<70 below
.95V the lower tiers dominate the top recurrence by endpoint
comparison. Thus use 116/115 at 29 and 296/227 at 37.

The order 37,29,29 followed by an ordinary move exceeds U by
noLargeTwoMedium. In particular among four disjoint exceptions
a squared norm of 37 forces at least two sign vectors. Indeed
no second 37 is possible and any two 29s could be moved next.
The matrix argument is outside Lean.

### Three large pairs force the fourth half-sum to be a sign vector

Let ab, ac, ad have squared norm 37. The remaining exceptional
pair cannot also be large. Suppose its squared norm is 29.
Choose two of the large edges whose moves preserve this norm.
If the fourth edge avoids a, at least two large edges are disjoint
from it because joining two leaves would create a triangle. If
it contains a, its half-sum has just one coordinate of magnitude
three. Choose two leaves whose coordinates have magnitude one.
At each chosen leaf the entry from a is -5, so the other entry
must be 3. Moving the large edge changes the half-sum coordinate
from -1 to 1. The two changes affect distinct coordinates.

Move the chosen edges first. Their successive squared norms are
37 and 29 by the leaf-link rule. The fourth edge still has norm
squared 29. Move it third and apply noLargeTwoMedium, a contradiction.
Thus the fourth squared norm is 21 in every incidence pattern.
The Lean lemmas twoSafeMoves and threeLargeForceSign cover the
coordinate count and the conditional recurrence respectively.

### Counting norm losses over all move orders

Make a graph whose four vertices are the exceptional positions.
Join ab and ac exactly when bc=-1. A move at ab changes the
squared norm at ac by -8 in this case and by zero when bc=3.
There are no triangles of exceptional positions, so no other
move can alter bc. Distinct neighbors of a position affect
distinct coordinates, again by absence of triangles. Thus with
n_i=(norm_i^2-21)/8 the link degree is at most n_i and the
current index is n_i minus the number of already moved neighbors.

move_graphs tests all 64 link graphs for each sorted index vector
and every permutation until an exclusion occurs. It allows graphs
even if their incidence data are unrealizable. Each step uses the
uniform bound for the current index, and the affine maps are
increasing. If some n_i=2, the sum of indices minus the number of
links is at most three. This is the total index seen in any order,
since each link is charged exactly once.

If also no n_i vanishes, the sorted vector is (1,1,1,2) or
(1,1,2,2). In the latter case every degree equals its index and
the links form a four-vertex path. In the former there is just
one unused magnitude-three coordinate across the four vectors.

### A different test direction forces uniqueness at 37

In the weighted trace proof use a vector v with the signs of w,
magnitude t on its k exceptional coordinates and one elsewhere.
Take P=D-zvv' with the same two diagonal classes as before.
Then det P=x^k y^(21-k)(1-z(kt^2/x+(21-k)/y)) and
v'w=3kt+21-k. If 2w'H^(-1)w <= delta, Cauchy gives

    v'Hv >= 2(3kt+21-k)^2/delta.

Subtract z times this quantity from tr(DH) for an upper bound on
tr(PH). Compare its 21st power with 21^21 det(P)h. The script
tilted_trace uses (x,y,z,t)=(.067,.0344,.000638,5.84) at 29
and (.0572,.0359,.000519,4.78) at 37. It checks the minor
tiers beginning at .9998, .999, .995, .95 and .90 times V and
uses lambda<70 below them. The affine endpoint comparisons give
uniform deltas 1.0568 and 1.3507 respectively.

In a four-exception profile, move a norm-37 pair first. If any
remaining half-sum has squared norm 29, moving it next gives
tiltedExclusion. A remaining squared norm 37 is already excluded
by noTwoLarge. Thus all remaining vectors are signs immediately
after the first move. Each lost at most one index, so the original
37 is unique and every original 29 must be linked to it. There
are at most two such links. The updated move_graphs check leaves
just three sorted profiles containing a 2, each with a unique
link graph. This supersedes the earlier multi-large cases.

## Stability after the fourth move

For an ordinary positive definite matrix with determinant P > 456.91 V,
the graph of entries 3 is a union of cliques. Exact comparisons are
in clone_stability.

Delete a positive edge's endpoints, leaving H of determinant h <= V.
Write A,B,c for the squared lengths and inner product of their
external profiles x,y under the inverse of H. Put a,b=(A+B)/2 +/- c
respectively. In the difference and sum basis the Schur formula gives
P/h=(20-b)(26-a)-(A-B)^2/4, with both factors positive.
Copying either external profile to the other endpoint gives determinants
20h(26-2A) and 20h(26-2B). Each is at most U since a positive result
has positive definite Schur complement. Their mean is at least
20P/(20-b)-20bh >= P+b(P/(20-b)-20V), increasing in b.
For m differing entries, b >= 8m/(20+3m) by Cauchy applied to x-y
and the absolute row sum bound on its support in H.

Above 459 V even m=1 makes the mean exceed U. Equal profiles on
each edge force clique components, and only partition (3,4,4,4,4,4)
qualifies. Above 458.42 V, m>=2 is impossible and m=1 forces both
copies above 459 V. Their edge counts would differ by two despite
having the same partition. Thus this range also forces cliques,
all of size at least three by enumeration.

Above 456.91 V, m>=3 is impossible and m=2 forces both copies above
458.42 V. A vertex joined to the twins in only one copy belongs
in the other to an external clique of size at least three. That
whole clique changes adjacency to the twins, contradicting m=2.

If a nonclique example remains, choose one maximizing P. An induced
path A-B-C exhausts the mismatch allowance on both edges. Every
outside vertex sees all three or none. Two common neighbors must
be adjacent since otherwise the edge from A to one sees discrepancies
at C and the other. No common neighbor can see a vertex missing
the path, by the same argument. This component is a clique minus AC.
Every other component is complete since cloning on a mismatched
edge there strictly increases P for one choice while preserving the path.

For defective size j remove the local all-ones term 4J before
subtracting global J. The residual block has diagonal 20 and one
symmetric pair -4, determinant 384 times 20^(j-2), and inverse
entry sum w=1/8+(j-2)/20. Restoring 4J and subtracting global J
by the determinant lemma gives the formula in defect. The maximum
occurs at j=3 with five fours and is below 456.91 V, a contradiction.

Four unlinked 29s exceed 458.42 V after the moves. A 37 moved first
followed by three signs exceeds 456.91 V. In either case the former
exceptional pairs are now nonedges between cliques with no common
positive neighbor. Thus every original magnitude-three coordinate
must disappear via a link (exceptional triangles were excluded).
This excludes four unlinked 29s and requires both links at the 37,
leaving only (0,1,1,2) among profiles containing a 2.

## Tight nine-vertex branch structure

At a vertex i with three distinct neighbors j,k,y, each of j,k,y has
degree two when cover.length <= 9. Indeed, if a neighbor j had two further
neighbors r,z, then nonBipartiteAdjacentBranches gives cover.length >= 10.
Minimum degree two supplies the unique other neighbors p,q,r. They are
distinct: if p=q, then j and k have the same two neighbors i,p, which
contradicts imageNeighborhoodAntichain. Thus i,j,k,y,p,q,r are seven
distinct vertices, and nonBipartiteBranchDegree forces cover.length = 9.

Inward23.lean proves this as nonBipartiteCoverNineNeighbors. The new
tests/cover_nine.py fixes the seven vertices and exactly enumerates all
19 remaining admissible edges, rejecting triangles, pentagons, nonpositive
or excessive degrees, bipartite graphs, and comparable neighborhoods.
Exactly six labeled graphs survive, and every one is a theta graph with
branch path lengths 3,3,4. This finite classification is Python-only;
Lean certifies the local degree-two and tightness statement, not the full
theta uniqueness.

A further Lean consequence, `nonBipartiteCoverNineBranchNonadjacent`,
shows that the three other neighbors p,q,r are pairwise nonadjacent.
Indeed, each of p q, p r, and q r would complete a pentagon through
the fixed tree: i-j-p-q-k-i, i-j-p-r-y-i, or i-k-q-r-y-i. The Python
check also records the degree sequence and the two-one attachment split
of p,q,r at the second degree-three branch vertex.

`nonBipartiteCoverNineNeighborRestrictions` fixes all possible neighbors
of p,q,r: p can only see j or vertices outside the seven, q only k or
outside vertices, and r only y or outside vertices. The forbidden edges
to i and to j,k,y come from triangles and the exact degree-two facts;
edges among p,q,r were excluded above. Python asserts the same neighbor
inclusion and that each of p,q,r has at least one neighbor among the two
remaining vertices S,T.

Since every vertex has degree at least two, each of p,q,r must have
a second neighbor besides j,k,y. The restriction theorem therefore
forces a neighbor outside the seven vertices. Lean proves this as
`nonBipartiteCoverNineOuterNeighbor`; the Python check already records
that each of p,q,r meets one of the two remaining vertices S,T.

Since there are three outer tips and only two remaining vertices,
two of p,q,r must have a common neighbor outside the seven vertices.
Otherwise three distinct outer neighbors together with the seven
tips would give ten covered vertices, contradicting `cover.length ≤ 9`.
Lean proves this as `nonBipartiteCoverNineOuterCommon`. The Python
check also verifies that exactly one pair of tips shares a neighbor.
A shared outside neighbor cannot touch the original center i:
otherwise i would have the four distinct neighbors j,k,y,z, and
`nonBipartiteFourNeighbors` would force cover.length ≥ 11. Lean
records this as `nonBipartiteCoverNineOuterCommonNoncenter`.
The exact degree-two facts at j,k,y then exclude the other three
core vertices as well, giving `nonBipartiteCoverNineOuterCommonCoreFree`:
a shared outside neighbor sees none of i,j,k,y. The Python check
asserts the same core-free property.

If one outside vertex z were adjacent to all three outer tips p,q,r,
then applying `nonBipartiteCoverNineNeighbors` at z forces p,q,r to
have degree exactly two, with other neighbors j,k,y respectively,
and forces cover.length = 9. Lean proves this conditional statement
as `nonBipartiteCoverNineOuterThreeDegreeTwo`. The Python classification
confirms that no surviving graph has such a three-way outside neighbor;
all three tips have degree two.

An outer tip cannot have two distinct neighbors outside the seven fixed
vertices. If p had two such neighbors z and w, the restriction theorem and
the degree-two facts would make every edge inside a nine-vertex list L
either join the core set {i,p,q,r} or stay inside {j,k,y,z,w}. Both parts
are independent sets: the six core edges follow from triangles and the
neighborhood restriction, while the other ten edges follow from triangles,
the absence of five-cycles, and the core-free condition for z and w. This
would give a two-coloring of the image, contradicting the hypothesis.
Lean proves this as `nonBipartiteCoverNineTipUniqueOuter`. The Python
check asserts that every outer tip has exactly one neighbor in {S,T}.
Combining the unique outside neighbor with the neighbor restriction and
minimum degree gives `nonBipartiteCoverNineOuterExactNeighbors`: each of
p,q,r has degree exactly two, and its neighbor set is exactly its fixed
partner together with one outside vertex. This removes the earlier
three-way-neighbor hypothesis from the degree-two conclusion.

One outside vertex cannot serve all three tips.
Lean proves this as `nonBipartiteCoverNineOuterNeighborDistinct`.
If z were adjacent to p,q,r, the degree-two facts confine every neighbor
of any other covered vertex to z, so minimum degree makes the eight named
vertices cover the whole image. Splitting them as {i,p,q,r} and
{j,k,y,z} would then give a two-coloring, contradicting non-bipartiteness.
The Python check records that the three unique outside neighbors occupy
exactly two of the two remaining vertices.

Suppose p and q share the outside neighbor z and r has the outside neighbor w.
Then `nonBipartiteCoverNineSharedOuterStep` proves that z is adjacent to w,
that z has neighbors exactly p,q,w, and that w has neighbors exactly r,z.
In brief, w needs a second neighbor. It cannot touch i (four neighbors),
j or k (five-cycles), y (a triangle with r), or p,q (their degree-two sets).
A new vertex outside the named nine would give ten covered vertices, so the
second neighbor is z. The same exclusions give the two exact neighbor sets.
The Python check asserts both sets on every survivor.

Together these facts give `nonBipartiteCoverNineTheta`: after permuting
the three neighbors j,k,y, there are tips p,q,r and outside vertices z,w
with p,q meeting z, r meeting w, and z joined to w, and all four neighbor
sets are exact. Thus the covered graph is the theta graph with branch
vertices i,z and the three path lengths 3,3,4. The theorem states the
three possible pairings with the predicate `ThetaAt`. The predicate also
fixes the neighbor set of each of j,k,y to its center i and its tip, so no
other edges remain. The Python check verifies that the second degree-three
branch vertex is the shared outside neighbor and has the two-one attachment
to p,q,r.
