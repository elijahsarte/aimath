# Full triangular moments of the unused tensor price

Author — OpenAI Codex

Keep the hypotheses, scaled deformation and notation of trace_credit.md.
The following argument replaces the incircle-only estimate of the
discarded price. It is informal. The conditional upper is **.471857881289**.

## Reducing area to three radii

Let L be the local logarithm in disk_credit.md and F=(L′)² on the
central triangle, using the chart of the tile being priced. For its
vertices v=−1,−n,−n² and area A=3√3/4,

    ∫ F dArea = (2A/3) Σᵥ ∫₀¹ (1−r) F(rv) dr.

For a triangle scaled inwards this follows from integrating over the
boundary the form conjugate(W) F(W) dW/(2i). On each side replace
conjugate(W) by the complex affine function of W agreeing there and
deform the integration path through zero. The two contributions on a
radius combine into a linear function vanishing at the vertex. The
coefficients, including the direction of dW, are equal by rotation;
testing on F=1 gives 2A/3. The same argument applies on the original
triangle by taking the limit. The inverse has square-root branching
at each vertex and its value is away from the source pole. Hence
F is bounded by a constant times inverse distance, integrable in area
and dominated on each shrunken radius after the factor 1−r.

Let M be the normalized integral of |L′|² from strip_simpson.py.
Multiply the displayed complex integral by 1/(2π), conjugate in
the even case, then multiply by −n^(2(s+j)) to obtain J, the normalized
integral of the complex physical gradient squared. For the price
difference with diagonal a,b and off diagonal c the rebate is exactly

    ((a+b)M + Re((a−b−2ic)J))/2.

Use a lower bound on M since a+b≥0. The script also checks the Jensen
rebate is no larger to within 10⁻¹⁶ at every key.

## A bounded analytic coordinate

Set h(r)=−f(−r) for the central inverse. Along v=−ω with ω³=1,

    F(rv) = (1−|z|²)² h′(r)² / ((ω h(r)+z)(1+ω h(r) conjugate(z)))².

Here z is the chart preimage of the source origin. The inverse
continues throughout the open disk about −1 of radius √3 after
unwrapping its branch there. This follows from reflected_bridge.md
by path continuation since that disk contains no other vertex and
one loop has order two on the inverse branches. Thus h(1−t²) maps
|t|<3^(1/4) into the unit disk, taking the branch determined at t=1.

Take R=1.3, t=(1−Rx)/(1−x/R) and H(x)=h(1−t²). The map x↦t/R
is a disk automorphism, so H is a disk map. Integrate over
0≤x≤1/R, replacing h by H and (1−r)h′²dr by

    (1−Rx)(1−x/R) H′(x)² dx / (2(R−1/R)).

The removable branch endpoint needs no additional approximation.
Compute 106 Taylor coefficients of h/α at zero using the normalized
ODE of strip_certs.md, with 180 terms in the integral enclosure.
Use the binomial theorem to compose each term with

    1−t² = (2(R−1/R)x + (R⁻²−R²)x²)/(1−x/R)².

Only then multiply by α. By the disk bound every remaining coefficient
of H has absolute value at most one. The geometric series and its
derivative enclose the tails at each quadrature node.

## Quadrature and status

On the real interval |H|≤.606 by monotonicity toward the source
vertex in strip_weights.md. In disks of radius .04 about this interval
we have |x|<.81 and |H′|<3 by Schwarz–Pick, giving |H|≤.726.
Each priced chart satisfies |z|>.80. The denominator before squaring
has modulus above .02 and the polynomial factor multiplying H′² has
modulus below four. Thus 90000 bounds the integrand. On each of
90 equal panels enclose the exact integral by degree-14 closed
Newton–Cotes. Exact monomial checks verify all weights. For panel
halfwidth δ the Taylor tail about its midpoint is bounded by
90000 (δ/.04)^15/(1−δ/.04). Multiply by one plus the sum of absolute
weights and the total integration length for a global error.

Run python3 -B research-campaign/bloch/face_credit.py after the
radial_credit.py prerequisite. The 78 mixed-face rebates sum to
more than .00000204676996 and the total gain exceeds .00000799428083.
These are exact arithmetic checks under the stated analytic premises.
No new Lean claim.
