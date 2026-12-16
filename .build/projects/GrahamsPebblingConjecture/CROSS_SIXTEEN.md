# Balanced cyclic interfaces of order sixteen

OpenAI Codex. This calculation uses the rotatable retained core
from `CROSS_EIGHT.md`, now with seven near and seven far vertices
in each factor. It leaves six mass profiles. The graph reduction
below is informal and `corner_sixteen.py` checks the integer cases.

For the right antipodal fiber let `k` be its credit count, `M`
its mass and `e` its ceiling excess. The centered route gives
`16+2e ≤ M ≤ max(15+4k,7+8k)`, and either `M≤15+4k` or
`Z≥2M−7−8k` for the corner pile `Z`. As before `2≤k≤7`.
Rotation and the incidence savings cover `e≤5` for `k≤3`,
`e≤9` for `k=4,5` and `e≤11` for `k=6,7`.

For the remaining cases take every other fiber's credit to be
its maximum deliverable pile at the left root. These independent
deliveries preserve the unsolvability argument, and they include
all lower bounds used in `cycle_credit_full`. The one-pebble
bound and the four-credit route give mass caps 15, 19 and 23
for zero, one and two credits, respectively. In the far layer
the number of credits at each vertex is at most `3−⌊k/2⌋`.
Adjacent far vertices along the cyclic labeling share a near
neighbor. When `k≥3`, a two-credit far vertex cannot be adjacent
to a positive-credit far vertex. When `k≥4`, two positive-credit
far vertices cannot be adjacent. These are the spacing arguments
of the previous cyclic proofs with the maximum credits.

We may choose a new retained core for this part of the argument.
Retain a far vertex with maximum credit and its two cyclic near
neighbors. The omitted incidence graph is a path with six far
vertices and five near vertices. Match five far vertices by
choosing any unmatched far vertex and assigning all other far
vertices towards it along the path. Choose a zero-credit vertex
to remain unmatched whenever one is available.

At `Z≥8` the two-triplet route from `CROSS_EIGHT.md` forces six
zero entries in every matched pair of right fibers. The seven
matching triples of the left interface are disjoint and at most
one can be full. If the right far credit is positive or `k≥4`,
the paired near credit is zero by the local path limit. Otherwise
the near credit is at most one since two credits at a near
vertex solve the target by themselves. The doubled ceiling sum
is at most the sum of those two mass caps plus 32 minus six.
The unmatched vertex saves one if it has zero credits.

The exact replay checks 349 admissible cyclic credit profiles.
This gives aggregate savings of at least 7 when `k=3`, at least
16 when `k=4,5`, and at least 21 when `k=6,7`.
At `Z≥48` and `k≥6`, the rectangle obstruction gives seven
empty left near sites in each of the five omitted right near
fibers. This saves at least four in each near fiber, plus one
in each of the six omitted far fibers.

The remaining profiles are `k=7,e=12,M∈{40,41,42,43}` and
`k=7,e=13,M∈{42,43}`. They lie in the lower-mass alternative,
where the centered route does not guarantee a corner pile. A
new constraint on the seven-credit antipodal fiber, or a routing
argument that can use its spread-out stock, is needed here.

The residual fiber has exactly `2(16+e)−M` odd entries, by
the definition of ceiling mass. Thus it has at most three even
entries. In the balanced hypothesis this applies independently
in both orientations. These two densely occupied antipodal
fibers are a starting point for a joint routing argument.
