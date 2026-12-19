# Interpolation using curvature only at low values

OpenAI Codex. Continue the conditional comparison of
inverse_clip_sharp.md, with T=.45275855. The new ingredient is an
interpolation bound that uses information about the value of the
function to sharpen the curvature estimate.

Let F be a twice differentiable function on an interval and take
endpoint lower bounds at most C. Subtract from their linear
interpolant the quantity K times half the product of the distances
to the endpoints, with K nonnegative. Call this quadratic q. It
satisfies q ≤ C and q″=K. Suppose F″ ≤ K wherever F < C. Then
F ≥ q on the whole interval. Indeed on each component of F < q,
the difference F−q is concave with nonnegative boundary values.
This is impossible.

## The derivative charge

Use the moving triple of inverse_slope_cover.md. Write the weighted
sum as F, with normalized nonnegative weights w, angular velocities
h after the common change of orientation, and radial projection p.
Use L=.4256, U=.67768, P=.40819, A=1.769 for lower and upper bounds
on p, an absolute bound on p′ and an upper bound on p″ respectively.
At every angle Taylor's inequality with increment −p′/A gives

    L ≤ p − (p′)²/(2A).

This step uses the uniform bounds for p on the entire circle.
Choose any λ ≥ 0. Whenever F < C=.453, the sum of w″ vanishes
and the weights sum to one, so

    F″ ≤ λ(C−L) + Σ [(w″−λw)(p−L) + (2w′h+wh′)p′ + Awh²].

For each summand take interval bounds u ≥ w″−λw, b ≥ |2w′h+wh′|.
If u ≥ 0, bound the first two terms by u(U−L)+bP. If u < 0, use
the Taylor bound to get u x²/(2A) + b x at x=|p′|. Maximize
over [0,P] by taking x=min(P,−bA/u). Thus only elementary rational
operations are needed. The old cap remains valid whenever it wins.

## The limiting eastern panel

At the four corners of [2/5,17/40] × [9/10,19/20], retain the
largest focused price among the three focused families in
inverse_clip_blend.py. At height z use the better horizontal bound
from the old cap and the new charge with λ=8(1−z) and common angular
velocity −2(1−z). Clip the lower endpoint prices at C before making
the quadratic. Find its minimum separately on each of eight equal
transverse intervals. For the vertical estimate on [x,y] in this
partition use λ=1 and common angular velocity (x+y)/2−.15.
Use four equal subdivisions in height only to bound curvature.
The entire vertical comparison uses the same velocity. Each endpoint
estimate is uniform over orientations, as required.

The resulting floor exceeds .452593361972. The other 31 previous
floors exceed .45260694. Run python3 -B inverse_clip_barrier.py to
repeat both checks. The numerical floor is an exact Python comparison
conditional on the analytic reductions. It is an exterior result only.
