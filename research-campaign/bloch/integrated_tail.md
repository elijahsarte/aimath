# Integrated Cauchy bound near the tangential endpoint

OpenAI Codex. This calculation takes place on a translated disk
as in side_disks.md. The Cauchy majorant there is largest at one
point of the diameter. An area estimate avoids charging this worst
error across the whole disk. Put A² ≥ 1/4 + (δ+r)² and write
η=x+iy, x≤0. The local chart satisfies

    |W|² = 1/4 + x + δ² + 2σδy + |η|²
         ≤ A² − (−x + 2δ(r−σy)).

For a contour radius R>A let M majorize |L′| on that contour.
Cauchy bounds the derivative tail starting at degree N by
M(|W|/R)^N/(1−A/R). Write λ=N/(2A²). Using 1−u≤exp(−u)
bounds the variable factor (|W|/A)^N by

    exp(λx) exp(−2λδ(r−σy)).

Integrating in the larger quadrant x≤0, σy≤r gives 1/(2δλ²)
on one half, before division by 2π. Therefore in the original
pairing bound, which uses the full disk area and the maximum of
the two half errors, the uniform estimate may be multiplied by

    min(1, 1/(3 δ λ² r²)).

Indeed the half-disk area is πr²/2 and π>3. Also retain the
factor 1−a² in the spectral_modes.md logarithmic derivative
estimate by the same inequality |z|≥a. This bound works with
the full normalized test gradient, including the mode at m=0.

The radii may be optimized separately for the two offsets of
every edge. For δ=.433+r and 0<r≤.144, the minimum distance
to the corner from the center of any translated disk is
√3/2−.577 > .288. This exceeds the sum of any two small radii.
The separation argument in side_disks.md still holds, and each
translated disk is tangent to the midpoint disk on its own edge.

## Two additional projected tests

On each translated disk include the kink of order p=e+1 for e=0,1
from spectral_modes.md. Use only the nine smooth modes of
side_disks.md. For the projection on the smooth mode of order m
with the same e and m+e even, write q=p+m+2. The radial integral
after applying the negative Laplacian to the smooth mode is

    r^(q+2) (1/q−1/(q+2)).

Multiply by 2(m+1)/π times J(p−m)+(−1)^e J(p+m), with
J(d)=−2 sin(dπ/2)/d for odd d. This is the j=0 specialization
of spectral_modes.py, obtained by combining both halves and
expanding the real product in cosines. Subtraction of the
enclosed coefficients gives a lower bound on residual forcing
squared and an upper bound on each squared residual norm.
Tangential parity gives orthogonality between the residuals.

## Pricing with adaptive supports

Run python3 -B adaptive_disks.py. For each representative edge take
the largest projected credit separately for each sign among radii
.080, .107, .124, .134 and .144 with certified contours. The two
choices are compatible by the separation argument above. Sum them
with the original rescaled midpoint credit, then select the edges
as in metric_price.py. Reusing the direct floor of kink_reprice.py
gives a correction above .000001308906178 and conditional upper
**.471856375667**. This replay uses the integrated Cauchy bound.
The stronger result of positive_chart.md permits all five radii
even for the charts with the smallest pole modulus.
