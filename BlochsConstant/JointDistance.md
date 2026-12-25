# Joint angular penalty on the shifted grid

The reference is commit 2bc081f, research-campaign/bloch, specifically
inverse_contact_coupled.mixed and inverse_contact_shifted.DATA. The
current main tree lacks those files. This is an independent calculation.

For adjacent nominal angles L,R let h = R-L and t = (angle-L)/h.
Let m,n be the positive mu numerators. Write e,f for the individual
absolute angle error bounds. For degree d, put r=d/2000. Integrating
the finite geometric expansion of 1/(1+x²) from 0 to r bounds
2 atan(r) between the degree seven and nine alternating sums doubled.
Take the larger distance from the nominal angle to these endpoints.

For 0 ≤ t ≤ 1 the triangle inequality bounds the weighted squared
distance to the two true angles by

    P(t) = (1-t)m(ht+e)² + tn(h(1-t)+f)².

The reference full-segment separate bound has maximum
D = max(m,n)(h+max(e,f))². The script computes P/D. Its largest
segment maximum occurs at the pair 84949,88941 microradians and lies
in [0.2499903232, 0.2499903234]. Every pair passes the strict 1/4
test. This is a comparison of maxima. A pointwise factor of four
does not follow, especially on a narrow interval.

## Certificate and use

Cubic.lean proves the polynomial identity, both subdivision identities
and the coefficient upper bound over rational numbers. For x=1-t,
y=t, the four Bernstein weights are nonnegative and sum to one.
The same algebra works over the reals, or extend the rational bound
by continuity. Python checks the data and traverses the subdivision
tree separately. Each discarded leaf has all coefficients below the
best sampled value plus tolerance. The best value never decreases.
Repeated bisection terminates because the restricted coefficients
converge uniformly to endpoint values (each is a fixed multiaffine
polynomial evaluated on triples from the shrinking interval).

For use in a box, first split at nominal nodes. Multiply the normalized
coefficients by D K/(2 times the mu denominator), assuming K ≥ 0.
Remove the old squared-distance contributions from the two endpoint
prices. Pass the remaining prices to restricted with the normalized
angle interval. It adds the affine price by degree elevation and
evaluates the symmetric multiaffine form with zero through three
arguments at the upper endpoint, the rest at the lower endpoint.
On the diagonal this form equals the cubic, so expansion gives exactly
the restricted coefficients. Use enclose's upper endpoint and retain
the smaller of this and the existing valid box bound. Keep all other
error terms. No full cover or improved Bloch constant is claimed.

Run from this directory with Lean 4.37.0-rc1 and Python 3.12

    lean -j1 Cubic.lean
    python -B joint_distance.py

## Signed displacements and a tangent certificate

Let δL and δR denote true minus nominal angle. The actual squared
distances are (ht − δL)² and (h(1−t) + δR)². For each write (z+w)²
with z ≥ 0 and w in [A,B]. Bound the cross term above by 2zB and
below by 2zA. Bound w² separately by its extrema on [A,B], including
zero when the interval contains zero. This remains valid if z+w
changes sign. The upper polynomial never exceeds P since B ≤ max(|A|,|B|).
Both polynomials use the original D for normalization.

For the upper cubic F(t) = a + bt + ct² + dt³, choose s by 48
bisections using the sign of the derivative. The identity

    F(t) − F(s) − (t−s)F′(s) = (t−s)² (c + d(t+2s))

reduces the upper certificate to four inequalities. Check that the
last factor is nonpositive at 0 and 1 and that the tangent at these
same endpoints lies below the cap. Both checks extend by affine
interpolation. No root isolation assumption is needed. Evaluating
the lower cubic at s gives a lower bound for the actual maximum.

The largest improvement in the rounded upper bound occurs on
[100914,104904] microradians, from 0.2486345679 to 0.2484895341.
The actual normalized maximum on [84949,88941] lies in
[0.2499903232,0.2499903234]. Every other upper bound is at most
0.2498259123, so the maximizing segment is unique.

## Uniform separation over the offset intervals

The generated Lean statements now start with the eight triples of
nominal microradians, mu numerators and degrees. Node.low and Node.high
compute the rational Taylor endpoints. For any offsets x,y in those
intervals, segment proves an upper bound on the normalized penalty for
every t in [0,1]. The proof uses (err−x)(err+x) ≥ 0 to bound the
square, then applies the signed expansion and tangent certificate.

For the lower bound, fix the rational bisection point s. Lean checks
hs−high(L) ≥ 0 and h(1−s)+low(R) ≥ 0. Thus both squared distances
are minimized simultaneously at x = high(L), y = low(R). Evaluating
this corner avoids separating the linear and quadratic terms at the
witness. The sample theorems give a point attaining at least the
rounded lower bound for every admissible pair of offsets.

In particular sample84949 gives at least 0.2499903232. Each of the
six belowWinner theorems proves a strict bound below this same number.
The rounded upper bounds give a separation of at least 0.0001644109
from every competing segment, even if their offsets vary independently.
This establishes uniqueness of the segment only.

The formal result is rational. For real offsets and parameters use
density and continuity on the closed boxes with rational endpoints,
keeping the same rational witness. Extend the non-strict segment caps
first to preserve the strict gap. Grid provenance and the analytic
atan remainder estimate remain external. Check the generated statements
and proofs after running joint_distance.py.
    python -B certificates.py
    lean -j1 Cubic.lean

After changing the computation, regenerate only the marked suffix
with `python -B certificates.py --write` and rerun both checks.

## Uniqueness and location inside each segment

Fix admissible offsets x,y and write P for the actual normalized penalty.
With m,n divided by the common denominator, its quadratic and cubic
coefficients are

    c = m(h² + 2hx) − 2n(h² + hy)
    d = (n − m)h².

The largest c occurs at high(L), low(R). The coefficient d is fixed.
Checking c and c+3d at this corner bounds P″/2 by −9/10 everywhere.
The Lean theorem midpoint uses the equivalent algebraic identity
with w = (t+u)/2,

    4P(w) − 2P(t) − 2P(u) = −(c+3dw)(t−u)².

Thus two distinct maximizers would have a strictly better midpoint.
This argument needs the coefficients of P itself. An upper envelope
alone would not imply uniqueness.

For location, retain the quadratic remainder in the upper envelope
tangent estimate. Its affine factor is at most −9/10 at both endpoints.
For each previously certified pair L,M and contact s this gives

    P(t) + (9/10)(t−s)² ≤ M.

Every parameter reaching L therefore lies within radius r of s,
where r is the first positive multiple of 10⁻⁶ with (9/10)r² > M−L.
The generator computes r by integer square root and Lean checks the
strict inequality. The seven radii in grid order, in millionths of t,
are 11, 11, 15, 11, 11, 15, 15.

For the winning segment, peak84949 uses s = 140744501193203/281474976710656.
In particular the maximum lies in (0.50000991, 0.50003992), strictly
to the right of center for every allowed offset pair.

The Lean peak theorems are conditional on a rational maximizer, which
need not exist. For real parameters, extend the non-strict midpoint,
sample and quadratic inequalities by continuity as above. Compactness
gives existence, and the same midpoint and radius arguments then give
uniqueness and strict localization. Together with segment separation
this gives a unique global maximizing segment and parameter for each
fixed admissible grid in this normalized model.
