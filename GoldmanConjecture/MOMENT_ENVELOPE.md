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
