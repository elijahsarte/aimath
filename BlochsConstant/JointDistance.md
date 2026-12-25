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

Lean proves the signed square inequality, the expansion (use m/D
and n/D as weights), and all seven upper cubic bounds on rational
inputs. Continuity extends these bounds to real inputs. The atan
estimates, grid transcription, conversion to rational coefficients
and lower witnesses remain outside Lean. Run the following to check
the generated coefficients and proofs after running joint_distance.py.

    python -B certificates.py
    lean -j1 Cubic.lean

After changing the computation, regenerate only the marked suffix
with `python -B certificates.py --write` and rerun both checks.
