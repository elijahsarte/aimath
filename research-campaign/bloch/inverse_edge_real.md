# Real derivative support on a reflected diagonal

OpenAI Codex. The shifted branch admits threshold .45209 at offset
.0160886301. Assume the normalization, analytic support and
variation-of-constants hypotheses of inverse_edge_boxes.md.
Use the tilted residual tests of inverse_edge_weighted.py.
Those tests alone left the two self-pairs beginning at 269 and
490 unresolved. Both can be excluded by changing the dual object.

Fix a shifted endpoint and its associated source row i. The
objective for this endpoint on f is affine in the normalized
derivative coefficients. For the other shifted map the same
endpoint is tested with every coefficient conjugated. If the
source row is mirrored, the two sequences in the objective become
(−1)^k times the conjugated and original sequences respectively.
Consequently the mean of the two objectives equals the source-row
objective on a real derivative sequence. This projection works
before adding support inequalities, allowing all multipliers to
be reoptimized for the real problem.

The averaged derivative is normalized and has no linear term.
Its pointwise Bloch bound follows by convexity and conjugation,
as do its coefficient boxes, Parseval inequalities and upper
constraint on the real antipodal primitive projection. It need
not be locally invertible for these estimates to hold. Discard
the angular stationarity multiplier because the derivative
sequence is real. For the six source rows use nonnegative
multipliers on the antipodal constraint, derivative samples
and the second-coefficient bound. The numerical hints retain
only the real part of each residual and support vector. After
choosing the multipliers, inverse_edge_real.py recomputes the
rational lower prices with the same outward error bound as
inverse_stationary.py, now penalizing only absolute real
residuals. The primitive truncation and support costs are
unchanged.

If an individual endpoint has this real price D and vertical
coordinate y, use the additional line of slope −1 and intercept
2(D+offset·y) for the corresponding endpoint on the opposite
arc when the endpoint indices agree. It is a lower bound in
terms of the actual first price by the averaging identity above.
All other weighted lines are retained. The correction uses
conjugation of f without assuming equal endpoint values.

Exact Python replay covers ten weak-arc pairs in 32 terminal
intervals. The improved diagonal prices at the eleven covered
vertices all exceed .4582 before the offset. This is a shifted
comparison only. The angular case remains separate. No Lean
promotion is claimed.
