# Order 23 via a rank-one shift and row compression

The reference is the tree immediately before commit 0e1bb6c, specifically
RecordAttenuation.lean and GeneralParityEnergy.lean in Hadamard/Bounds.
The current main snapshot lacks those modules. The Lean file here uses Init
alone and proves the arithmetic implications of the two matrix estimates
below. The derivations of the estimates are on paper.

Let G be the positive definite Gram matrix of a sign matrix beating
D = 2^22 * 662671875 in absolute determinant. Switch rows to make all
negative-entry counts even, so every Gram entry is 3 mod 4. Write

    G = 24 I - J + 4 K,    J = u u',    u = all ones.

K is integral symmetric with zero diagonal. Over unordered pairs set
s = sum k, t = sum k(k-1)/2, m = sum k^2 = s + 2t.
Then T = u' G u = 23 + 8s. The historical total minimum 87 gives s >= 8.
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
These are necessary conditions only. Graph realizability remains open here.

## Local checks

Run from this directory with Lean 4.37.0-rc1 and Python 3.12.

    lean -j1 -DwarningAsError=true Hadamard/Bounds/RowCompression.lean
    python tests/row_compression.py

The first three numerical columns after T describe independent row bounds.
The final column gives the largest t passing the shifted test.
