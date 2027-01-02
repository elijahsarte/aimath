# Discarding impossible positions of a shifted-circle minimum

OpenAI Codex. Under the analytic hypotheses of inverse_edge_integrate.md
the shifted comparison reaches .45275 at vertical offset .0201.
The angular branch is separate, and this does not change the
conditional global endpoint.

Consider a global minimum strictly below T on a closed arc of
width at most w<1 and support cap C>T. Write F for the corrected
projection. At angular distance x along that arc from the minimum,
variation of constants gives

    F(x)−T < (C−T)(1−cos x).

Indeed the starting derivative vanishes, the negative initial
value times cos x stays negative and the forcing is at most
C−T against the nonnegative sine kernel. This holds on either
side and includes a minimizing endpoint by periodicity.

At an endpoint with certified lower value L>T put

    u=min(2,2(L−T)/(C−T)).

The distance to that endpoint must exceed
2 arcsin(√u/2), hence exceeds √u(1+u/24+3u²/640) by the
positive series for arcsin. Round the leading square root down
to a multiple of 10⁻¹². Use zero for L≤T. In contrast to testing
both margins for positivity, this excludes a segment at one end
even when the other endpoint is below threshold. Discard the arc
if these two excluded lengths sum to more than w.

For a surviving arc, traverse from any chosen anchor as in
inverse_edge_integrate.md. The final partial arc has length at
most w minus the excluded length at the far endpoint. Substitute
this shorter length in the integrated curvature charge. Every
coefficient in the charge is nonnegative, so enlarging any
traversed distance to its bound preserves the upper estimate.
As before use only paths with total upper length at most one.
Combine the resulting two upper estimates with the existing
reflected dual lower prices for the anchor pair.

Exact inverse_clip.py excludes all 55 unordered pairs of ten
surviving arcs with least margin above .0013814. The proof
linking the rational tests to the analytic comparison is informal.
