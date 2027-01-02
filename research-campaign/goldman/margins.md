# Explicit improvements for degrees at most six and valence two

For an at-most-bivalent polynomial P of degree at most six on the open
unit disk, the following strengthened third and fourth coefficient
bounds follow by an **informal proof**. Subtract P(0) throughout.

    |a₃| ≤ (124/25)|a₁| + (99/25)|a₂|,
    |a₄| ≤ (79/5)|a₁| + (48/5)|a₂|.

Use the notation and elementary symmetric estimates in sextic.md.
Exterior factors of degree less than four are padded by zero
reciprocals. We may assume degree at least three. We do not assume
the counterexample localization for the original, larger constants.
As in sextic.md, bivalence also bounds the number of roots of P−w
in the disk counted with multiplicities by two, by perturbing w.

## A quantitative restriction in the opposite fiber

If a₁ ≠ 0, a violation of the new third row yields a root t of
a₁+a₃t+a₅t² with T=|t| < 25/62, as in sextic.md. If a₁=0 take t=0.
In either case P−w=(z²−t)Q for an exterior polynomial Q of degree
at most four and a suitable w. Normalize by Q(0). We have

    a₁=−tS,   a₂=1−tE,   a₃=S−tF,   a₄=E−tG.

Rotate so S=s≥0, choosing any rotation when s=0. The parameter t
rotates too but its modulus is unchanged. At z=−1 the arithmetic
mean of the four |1−xᵢ|² is at most 2−s/2. Hence

    |(P(−1)−w)/Q(0)| ≤ (1+T)(2−s/2)²,

where the quotient denotes the original polynomial after normalization.
On |z|=R=18/25 the corresponding modulus is at least
(R²−T)(1−R)⁴. The boundary value cannot be strictly smaller.
Otherwise a nearby point inside the disk but outside |z|≤R has image
within that smaller radius of w. Rouché gives two preimages of this
image inside |z|<R counted with multiplicity, contradicting the
third preimage outside. For s≥99/25 the boundary upper bound is
strictly below the circle lower bound even at T=25/62, and therefore
throughout the specified range. This proves s<99/25.

## Third row

Set A=124/25, B=99/25. For 0≤s≤2/5, the desired right side minus
|a₃| is at least

    B−s + T((A−2)s−B(2+s²/4)−4/3−s³/6).

It is positive at T=0. At T=25/62 the total linear coefficient
of s is nonnegative, and even the constant and higher terms alone
are positive at s=2/5. Affinity in T suffices.

For 2/5≤s≤B, the centered cubic estimate in sextic.md gives

    3(5−|H|/s) ≥ (13/4−1/s)(4−s²/4) > 3(5−A).

For the strict inequality split at s=2, evaluating the first factor
at each left endpoint and the second at each right endpoint.
Now a₃=S a₂+tH proves the claimed inequality.

## Fourth row

Set C=79/5 and D=48/5. If the origin is a double zero, the fourth
coefficient is bounded by 6|a₂| from the exterior quartic estimate.
If it is a simple zero and the only zero inside, the remaining at
most five exterior reciprocals give |a₄|≤10|a₁|. Otherwise use
the zero pair normalization of sextic.md and write y=|a₂|/|a₁|.
A violation would imply

    C+(D−6)y < |H|.

For s≤2/5 this contradicts |H|≤(s³+4)/3. For larger s we have
|H|≤5s, so s>C/5 and

    |a₃|/|a₁| > 3s²/4−2−s(5s−C)/(D−6) ≥ 16/3.

The last quadratic is concave on [C/5,4], and the endpoint tests
suffice. Thus the opposite pair has T<3/8. With the reciprocal sum
now belonging to this different fiber, the desired margin is at least

    CTs + D(1−T(2+s²/4)) − (2+s²/4) − T.

The expression is affine in T and concave in s. All four corners
of [0,3/8] × [0,4] give at least 1/40. This finishes the proof.

The standalone margins.py script checks all scalar endpoint estimates
using rational arithmetic. The complex analysis and algebraic argument
above have not been verified in Lean. The constants are sufficient and
no optimality is claimed.
