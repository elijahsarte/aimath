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

## Local checks

Run from this directory with Lean 4.37.0-rc1 and Python 3.12.

    lean -j1 -DwarningAsError=true Hadamard/Bounds/RowCompression.lean
    lean -j1 -DwarningAsError=true Hadamard/Bounds/MomentLoss.lean
    python -B tests/row_compression.py
    python -B tests/moment_loss.py

In row_compression.py the first three numerical columns after T describe independent row bounds.
The final column gives the largest t passing the shifted test.
