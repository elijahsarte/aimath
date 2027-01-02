# Adding derivative disks from dual residuals

OpenAI Codex. The shifted half of the conditional comparison
reaches .4492 at vertical offset .018, thus target center .133i.
The complementary angular test must also be checked at this
threshold for a joint result.

## Numerical proposals

Start from inverse_support.py with one Parseval radius ρ=.95,
the coefficient boxes and the stationarity equation of
inverse_stationary.md. For a complex residual rₖ in the lower
dual, minimize the real part of Σ rₖ aₖ under
|aₖ|≤bₖ and Σ ρ^(2k)|aₖ|²≤(1−ρ²)⁻²−1.
The optimizer for a fixed positive penalty τ is

    aₖ = −conj(rₖ) min(bₖ/|rₖ|, 1/(τρ^(2k))).

Use bisection to approximately match the Parseval budget. The
resulting coefficients are for separation only. Evaluate the
truncated derivative with these coefficients on the lattice
of step 1/80 through radius .9. Seek a point z where the modulus
exceeds the derivative envelope plus the truncation tail.
At such a point V is the value of the truncated derivative.
Use a rational approximation to η=conj(V)/|V| on the unit circle
and add the derivative inequality in direction η to the lower dual.
Up to 18 separated locations per round are used. Retune the dual,
then repeat. Run python3 -B inverse_exchange.py for the discovery
calculation. The numerical proposal need not be optimal, and a
missed violation in the separation algorithm is harmless.

## Exact verification

inverse_scatter.json stores positive multipliers with the same
integer units as inverse_support.json. Each record also contains
a list of additional derivative constraints after removing unused
ones. An entry [i,j,a,b,d] uses z=(i+√(−1)j)/80, where the imaginary
coordinate is j/80, and η=(a+ib)/d. Each such entry inherits
the radius_dual47.sample validation of the norm, integer types,
and 0<|z|≤.9. As before, the inequality follows from the derivative
envelope and the Taylor tail. The role of the newly chosen
direction is exhausted by |η|=1, irrespective of the approximations
made during discovery.

Run python3 -B inverse_scatter.py for the independent arithmetic
test. It reconstructs 13 changed samples, prices all endpoints of
a closed 22-arc chain, and runs the rational unequal-endpoint
comparisons. The archive order fixes all indices. This is an
informal analytic deduction with exact Python calculations.

## Covering the complementary branch at .4492

At threshold and target .4492 the single-anchor test of
inverse_band.py still applies. Of 73 strip intervals the previous
test leaves four from 3/8 to 2/5. Of the other 904 interior cells
outside the band, the successive numbers left by the ordinary
checks are 157,155,45,17,10. Those ten have t between 2/5 and
17/40 and v at least .975.

Extend the disk exchange procedure to the balanced triple
objective. The additional constraints now available include three
antipodal lower bounds, one per ray. The dual weights of these
constraints must all be nonnegative. The old hybrid replay
supports them directly. Call inverse_arc.generate on the three
keys with t=3/8, 2/5 and 17/40 at v=.95. Hints use one Parseval
radius .95 and three rounds of exchange. Only the rational witness
matters. inverse_arc.json encodes the key, a list of positive
index-weight pairs, the added disk rows and the three nonnegative
antipodal weights, again in units of 10⁻¹⁴ for all multipliers.

For each of the two consecutive intervals [a,b] at v=.95 compute
the moving-rotation horizontal lower bound F and vertical curvature
cap M over the rectangle up to v=1. The exact test gives

    F ≥ .4492 + M·.05²/2.

The antipodal hypothesis gives .4492 on the upper edge. Vertical
interpolation therefore covers both full rectangles. Their union
contains every residual cell, including the four strips. The
result is a joint conditional bound of .4492, with the standing
analytic hypotheses of lower_angular_complete.md. The holomorphic
inversion argument is discussed in inverse_disk.md. Reproduce the
two arithmetic branches with python3 -B inverse_scatter.py and
python3 -B inverse_arc.py. No formal endpoint is asserted.

## Continuing the derivative disk separation at .4495

OpenAI Codex. On the same circle, warm-start inverse_exchange.improve
from the existing inverse_scatter dual along with all its supplemental
derivative samples. Reoptimize indices 246,242,239,54,59,64 and the
additional index 249 at level .4495 for six separation rounds each.
Independently refine 45,25,128,232 at .450 for seven rounds and use
those results together with the first family. Index 249 starts from
an expanded original grid support. This is a numerical proposal
procedure, implemented by inverse_reflow.generate, with no reliance
on floating optimality.

After selecting a closed chain of 22 arcs and dropping unused rows,
the certificate retains 12 exchanged duals. The offset is .026 and
the center of the guaranteed disk in the shifted branch is .125i.
Evaluation uses price_grid at the original base threshold, followed
by the affine adjustment with the actual stored multiplier, even
for rows proposed at .450. The script python3 -B inverse_reflow.py
reconstructs all rational constraints and applies the arc comparisons
for .4495. This covers the shifted half only. The complementary
angular half requires a separate check. No Lean endpoint assertion.
