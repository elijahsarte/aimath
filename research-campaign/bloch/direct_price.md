# Direct interaction of overlapping shear fields

Author — OpenAI Codex

Under the assumptions of reflected_bridge.md adopt unsigned amplitudes
in millionths (5568,8011,6066,1213,3316,2930,0) and keep β=.7501.
The conditional upper before Poisson correction is **.471856938938**.
The arithmetic uses a numerical search only to choose the seven integers.
No optimality assertion is needed.

## Single strips

Write w=1−βa². In the horizontal frame the affine derivative and
conductivity of a strip of signed strength a in isolation are

    A = [[1,a],[0,w]],     T = [[w+a²/w,−a/w],[−a/w,1/w]].

Consequently T−I=−(a/w)J+hL+kI with

    h=((1−a²)/w−w)/2,     k=(w+(1+a²)/w)/2−1.

The symbols J,L are the shear and diagonal forms of tensor_price.md.
Thus over a positive strip and its mirror, and the three rotations,
the isolated gain is bounded below by

    6((a/w)l + h u − k m),

where l is the negative imaginary variation lower bound, u the real
variation lower bound and m the upper mass bound, all normalized as
before. Both h and k are nonnegative. Recheck all six active families
by the full Simpson and signed variation routines.

## Interaction

For the chosen amplitudes verify over all 106 patterns a positive
determinant and a squared circumradius at most one in Q(√3).
Allow ||A−I||<.04 in the homotopy argument. This still guarantees
positive determinant throughout, the vertex winding count, and
uniform ellipticity. Independently the trace check gives T≤1.025 I.
These checks replace the previous small-amplitude price condition.

From the full-face method use the two exact moments M,J₂ for each
mixed tile, enclosing M on both sides by the oriented integrals.
Take as signed difference

    D=I+Σ(Tᵢ−I)−T,

where Tᵢ means each active direction in isolation and T uses the
simultaneous shear. With entries D₁₁=a,D₂₂=b,D₁₂=c, the correction
to the isolated gain is precisely

    ((a+b)M + Re((a−b−2ic)J₂))/2.

This formula allows either sign. It vanishes off mixed tiles. As in
trace_credit.md, verify the common reduced words on all mixed keys.
The 78 terms yield a combined gain above .00000759413767 in addition
to the isolated .00000239727009. The total gain exceeds .00000999140777.

Run python3 -B research-campaign/bloch/direct_price.py. The optional
explore_price.py uses floating coordinate updates on the quadratic
approximation and verifies its proposed amplitudes by direct pricing.
The full comparison is informal and no Lean certification is claimed.

## Correction step

Recompute the disjoint incircle/edge tests from radial_credit.md for
the same amplitudes. In direct_correction.py the 106-matrix trace check
proves T≤1.011 I and ||T−I||≤.011 since the determinant is one. Thus
the earlier Cauchy estimate using .025 remains valid. Divide the sum
of squared pairings over Euclidean energies by 1.011, retaining the
old error allowances. The correction energy exceeds .00000069913326.
With the signed price this gives a conditional upper **.471856609051**.
Run python3 -B research-campaign/bloch/direct_correction.py after
direct_price.py.

## Simultaneous scaling

The correction has a large positive quadratic term. Rebalancing the
first-order and quadratic contributions suggests increasing all six
magnitudes by about 7.5 percent. Round in millionths to
(5986,8612,6521,1304,3565,3150,0). The complete interaction formula
and Poisson tests with trace cap 1.01134 give a total gain above
.00001074223997. The resulting conditional upper is **.471856584657**.
Run python3 -B research-campaign/bloch/rescale_credit.py after
direct_price.py.

## The seventh sign

In the quadratic search of explore_price.py allow either sign for
each strength. The seventh becomes negative because its overlap
with family two compensates the adverse first variation. Reversing
the shear on both members of this pair preserves the mirror symmetry
and normal displacement. For a negative strength a, the coefficient
a/w in the isolated gain is negative, so use the upper endpoint of
the variation magnitude from strip_family.py. The other two terms
keep their original bounds. signed_direct verifies this case; direct
still requires nonnegative amplitudes.

Take (5997,8667,6547,1298,3560,3152,−1033), in millionths. Execute
python3 -B research-campaign/bloch/reverse_shear.py following
direct_price.py. Its checks include the seventh real integral,
magnitude upper and mass bounds, all 106 masks and the trace test
for 1.01145. The total exceeds .00001075379563, improving the
conditional upper to **.471856579204**.
