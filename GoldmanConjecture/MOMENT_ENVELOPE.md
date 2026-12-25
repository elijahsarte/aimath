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

Run `lean Goodman/Global/DiscreteMomentGap.lean` for the abstract
weighted quadratic inequality and adjusted determinant bound, and `python moment_envelope.py` for exact
rational checks. The latter enumerates all ternary coefficient vectors
through p = 7 with weights j^2 times the coefficient divided by seven.
It checks the adjustment identity, endpoint uniqueness, inversion and the stability equality criterion.
The Lean theorem gap accepts a function c bounded by the quadratic on
the support. For stability take c zero at the endpoints and delta elsewhere.
The square-grid specialization and the attainment argument are on paper.
