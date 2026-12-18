# Two auxiliary heights near the antipodal edge

OpenAI Codex. Use the small-antipodal split S=.4518079942
from inverse_edge_quadratic.md. On the other branch, every bound
proved assuming the smaller split .4518063271 in
inverse_edge_velocity.md remains valid. Revisit the angular
rectangles against the goal .4518.

Refine [2/5,17/40] × [19/20,39/40] at height 77/80 and both last
rectangles [3/8,2/5] × [39/40,1] and [2/5,17/40] × [39/40,1]
at height 79/80. The extra five nodes use dual exchange witnesses
stored as integer rows. To propose them, average the rows from
heights 19/20 and 39/40 for the lower auxiliary line. For the
upper one, halve the 39/40 row and add 1/4 to each antipodal
multiplier at rays one and three. This amounts to using the exact
antipodal comparison at height one as one half of the proposal.
These seeds are numerical search choices only. The verifier
recomputes the residual, error and tail costs at the new positions.

Use eight transverse bands per rectangle. On each band take the
minimum of each horizontal quadratic interpolant restricted to
that band. Then minimize the vertical comparison over each of
the two half-height intervals. Start a separate orientation at
each interpolation because both height estimates are uniform.
Use the ordinary curvature choices below 39/40 and the fixed
velocity from inverse_edge_velocity.md above. This is a
conditional comparison under the same informal hypotheses.
