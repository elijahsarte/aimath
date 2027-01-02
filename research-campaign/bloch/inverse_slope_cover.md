# Recentered angular comparison at .45025

OpenAI Codex. Informal analysis under the same normalization and
analytic assumptions as inverse_quarter.md. All numerical bounds
used in the final inequalities are checked with rational arithmetic.

In moving.py write p for the radial projection and let wᵢ designate
the three balanced weights and gᵢ the three angle velocities. For
one interpolation coordinate choose a common angular velocity b by
one of the six rules of moving.py. Set hᵢ=gᵢ−b. The second derivative
of the balanced expression after this change of orientation is

    Σᵢ [wᵢ″ (pᵢ−c)+(2wᵢ′ hᵢ+wᵢ hᵢ′)pᵢ′+wᵢ hᵢ² pᵢ″].

The constant c can be chosen arbitrarily since the weights sum to
one. The endpoints of each interpolation interval give bounds uniform
over orientations so the integral of any one of these velocities
can be used as the change of orientation. Use c=.55164, absolute
bounds .12604 and .40819 on p−c and p′, and the upper bound 1.769
on p″ from inverse_slope_disks.md. Nonnegativity of the weights
allows the final one-sided bound. Inverse slope interpolation uses
the smaller cap among the six velocity choices on each segment.

The shifted comparison and the upper rim pass by inverse_next.py.
The reflected band and the rectangle of inverse_lowline.py use the
same .45025 threshold. Of 1,512 cells, 854 lie outside those angular
exclusions. Evaluate 1,023 corners, retaining the original projection
dual evaluations and assigning −1 at missing records. The latter
bound follows already from the uniform projection interval. At v=1
the antipodal hypothesis directly supplies the threshold. The
ordinary and new moving comparisons leave 280 cells. Two passes
of neighbor interpolation reduce this to 45 and then 17. A neighbor
pair along a grid line gives the linear interpolant minus the
one-sided cap times half the product of distances to the endpoints.
Using an already improved node on the next interpolation is valid
by induction since the bounds remain uniform over orientations.

The 17 cells are listed explicitly in inverse_slope_finish.py.
On the line v=.9 the two new prices at .3 and .325 use four rounds
of numerical exchange in inverse_slope_finish.generate and are then
repriced from rational data. They supplement the four existing
prices of inverse_lowline.py. The upper line at .95 uses the prices
of inverse_subarc.json and inverse_rim_refine.json. Between .9 and
.95 use horizontal then vertical interpolation with the new cap.
Also cover [.075,.10] × [.8,.9] by the same rule. The final test
checks inclusion of each remaining cell in the union of successful
rectangles.

The separate inverse_anchor_cap.py applies the same three constants
to the vertical factor in inverse_hermite.md. The identity for the
weight sum justifies the new center there as well. The fourth-order
horizontal estimate is unchanged. The reflected band alone passes
through .453321044186 on the trillionth grid, and the next grid
point fails for this fixed estimate.

Run python3 -B inverse_slope_finish.py for the combined shifted
and angular comparison. This is a conditional endpoint, without
formal verification of the analytic argument.
