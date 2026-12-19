# Local comparison along the shifted circle

OpenAI Codex. Retain the informal analytic hypotheses of
inverse_edge_cross.md. On the path from anchor a back to a
minimizer in arc i, omit the arc starting at a when a>i.
For the successive arcs in traversal order let w be the current
width bound, D the sum of earlier width bounds and C the current
curvature cap. Charge this arc only

    (C−T) w (D+w/2).

Indeed the corrected projection minus T has nonpositive value and
zero derivative at the minimum. In the variation of constants formula
for its value at a, the forcing on the current arc is bounded by
C−T and its kernel is sin of distance back to the anchor. For total
width at most one the initial cosine is positive and the kernel lies
between zero and that distance. Integrating D+s over 0≤s≤w gives
the displayed charge even if the final arc is partial. Sum these
charges before subtracting the anchor's offset correction.

Exact replay with python3 -B inverse_edge_integrate.py gives
T=.452339 at offset .01747. Ten individually weak arcs leave
55 pairs. The minimum joint margin exceeds .0015132. A test at
.45234 and .0175 introduced arcs 254 and 500 and exhausted these
witnesses. This failure of the test gives no upper bound on T.
