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

## Local checks

Run from this directory with Lean 4.37.0-rc1 and Python 3.12.

    lean -j1 -DwarningAsError=true Hadamard/Bounds/RowCompression.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/MomentLoss.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/SpectralBudget.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/CliqueColumns.lean
    python -B tests/cliques.py
    python -B tests/spectral_budget.py
    python -B tests/row_compression.py
    python -B tests/moment_loss.py

In row_compression.py the first three numerical columns after T describe independent row bounds.
The final column gives the largest t passing the shifted test.
