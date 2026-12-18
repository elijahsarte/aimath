# Applying the antipodal premise off the three rays

OpenAI Codex. Conditional bound .45205 at the opposite-circle
split S=.452085. Retain the hypotheses of inverse_edge_alt.md,
including the uniform lower bound S on antipodal projections
in the angular branch. Every calculation below is rational after
choosing the dual data. The analytic argument is informal.

## A different direction for the constraint

The three directions of the projection to be bounded are fixed
by the coordinates (t,v). The antipodal multiplier, however, can
be placed at **any** direction. This is useful when two nearly
opposite rays receive large positive multipliers in the earlier
hybrid witness. In particular, define

    e(h) = (1−h²+2ih)/(1+h²),     h real.

For a previous witness with multipliers a,0,c and a+c>0 take h
equal to t(a+vc)/(a+c) rounded to the nearest 10⁻⁸. This averages
the previous two half-angle parameters. The choice of h is only
a heuristic. The underlying inequality holds even if the two
nearby directions give very different antipodal means.

Write the derivative coefficients as bₖ. The antipodal premise
in direction e(h) gives the truncated constraint

    −Re Σ_{even 2≤k≤N} bₖ R (R e(h))ᵏ/(k+1)
        ≤ R−S+primitive_tail(R).

Multiply by a nonnegative weight λ and add the left side to
the original three-ray objective. Subtract the charged right
side in the final lower bound. Include all original derivative
support constraints and the coefficient penalty of hybrid.py.
In inverse_edge_focus.py the three-ray sum and this extra even
sum are computed separately. The integer error allowance uses
one extra product per coefficient, and the total absolute mass
includes λ. The final projection tail is charged as before.

## Exchange and validation

The old multipliers cannot simply be merged while the rest of
the witness remains frozen. At (17/40,19/20) that test reduces
the old price by more than .00020. Instead retain h, initialize
λ=a+c and optimize all weights again using the existing support
points. The numerical hint uses 200 iterations at radius .95.
Only the exact prices recomputed from inverse_edge_focus.json
are used. At the same position the resulting lower bound is
above .45222438, a gain exceeding .000168.

Ten such rows cover the three upper levels needed at the right
edge. At (2/5,9/10) retain the old inverse_angular_run.json row.
For t between 7/20 and 17/40, subdivide with spacing 1/40 and
use the vertical interpolation of inverse_edge_band32.md between
9/10 and 19/20. At t≥3/8 repeat between 19/20 and 39/40, and
between 39/40 and 1. Each panel uses two transverse bands and
four vertical subintervals for the curvature maximum, keeping a
single velocity over the entire height in each band.

The seven floors all exceed .4520572. Maximize with the old
bounds on these panels and retain every other exterior test.
The earlier 828-cell interior comparison already passes .45205.
No improved interior prices are needed. Run python3 -B
inverse_edge_focus.py for both branches from the original inputs.
The component replays used the fresh 991-price table identified
in inverse_edge_452.md.
