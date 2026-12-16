# The balanced eight-nonend case

OpenAI Codex. For n=18 and b=8, corner_frontier.py lists nine
triples (k,e,Z) still permitted by the scalar estimates of
CROSS_CYCLE.md, where Z is the provable lower bound on the corner
pile. It also verifies that a fixed directed path needs the
positive part of 2^d minus the weighted occupancy, with weight
2^i at distance i along the path from the corner. In fact this
formula follows by starting with demand one at the target and
working backward, doubling the demand at each step and subtracting
available pebbles, truncating at zero.

## Choosing the retained vertex after counting credits

An informal refinement for the balanced cyclic graph. Consider
all far vertices B, including the one that will be retained.
Call a vertex active when its ceiling mass is at least n and
heavy when it exceeds n. Fix the k credits at the farthest
fiber and use the spacing argument from CROSS_CYCLE.md.
Two distinct active far vertices sharing a near neighbor cannot
include a heavy one if k≥2.

If any far vertex is active, choose one such vertex as B_0.
A cycle can always be relabeled around it. Give each active
deleted far vertex incidence weight one and each heavy one an
additional unit. Every near vertex has total incidence weight
at most two. At each of the two retained near vertices the
weight from deleted far vertices is at most one, since the
retained active far vertex contributes to the original weight.
Therefore active+heavy≤paid+1 on the deleted part. If every
far vertex is low, the savings are at least b−1 immediately.
Either way the weakest saved amount for k≤3 is now b−2.

For k≥4 all active far neighborhoods are disjoint. Choosing an
active B_0 when available implies there are at most floor((b−2)/2)
active deleted far vertices. As before, every deleted near site
touching a deleted far site supplies a unit of savings. On the
cycle there are b−2 such near sites. Hence the savings for k=4,5
improve by one when b is even.

At n=18,b=8, this removes the k=3 and k=4 exceptions as well
as the lowest k=5 exception. The k=6,7 estimates are unchanged.
rotating_core.py verifies the incidence count in 5,892 exact
patterns through b=10. These checks and the routing proof above
do not establish the full eight-nonend product theorem.

CrossRotate.lean formally verifies the weighted incidence inequality
and the final rotation budget. The cyclic labeling that realizes
the capacity assumptions remains an informal argument. At the
balanced order 18 the six remaining (k,e) pairs are (5,11), (5,12),
(6,14), (7,14), (7,15), and (7,16).

## Stock along a product of two paths

OpenAI Codex. Take a simple three-edge path from the antipode to
the root in each factor. Their product is a 4 by 4 grid with corner
(0,0) and target (3,3). On any of its 20 shortest paths, retain just
one pebble at each occupied intermediate site. Backward demand shows
that the route solves the target if the corner pile plus the weighted
sum of these retained pebbles is at least 64. The weights along the
path are 2, 4, 8, 16, and 32.

`corner_grid.py` checks the six scalar cases remaining after
rotation and exhausts all smaller empty sets before recording the
minimum number of holes that block every shortest path:

| Corner pile | Minimum empty intermediate sites | Minimum sets |
| ---: | ---: | ---: |
| 29 or 33 | 2 | 1 |
| 34 | 4 | 1 |
| 37 | 5 | 2 |
| 40 | 5 | 1 |

At pile 37 both neighbors of the target must be empty since the
corner can send a pebble to either at cost 32. Three more holes are
necessary among layers two through four from the corner. Indeed,
extend each of the following chains to a shortest path:

* (0,2), (0,3), (1,3)
* (1,1), (1,2), (2,2)
* (2,0), (3,0), (3,1)

Any one fully occupied chain supplies weight 4+8+16, giving a
route with corner cost 36. The chains are disjoint, so each must
contain a hole. At pile 29 or 33 the two holes next to the target
already block all shortest paths for binary intermediate stocks.
This bounds what this test alone can do for three of the six scalar
cases.

`CrossPathStock.lean` proves the backward stock step, two
six-edge routing certificates and the empty-site consequence for
distinct stock locations. The grid enumeration and disjoint-chain
count are separate checks. The targeted Lean 4.37.0-rc1 invocation
passed with warnings fatal and the standard axioms.

## Charging the middle stock holes to matched fibers

Suppose both interfaces have the eight by eight cyclic labeling,
and consider the rooted product argument above. Fix one deleted
right far vertex `b` and its matched deleted near vertex `a`.
Write `u,w` for the left and right antipodes. For each edge `y~x`
in the full cyclic left matching (far `y`, near `x`), use the route

    (u,w), (u,b), (y,b), (y,a), (x,a), (r,a), (r,t).

The three middle sites are disjoint from the corner and supply
weights 4, 8 and 16. A corner pile of at least 36 therefore forces
at least one of those three sites to be empty. Distinct left
matching edges give disjoint triples. In particular there are at
least eight zero entries across the two right fibers.

When `k≥4`, the near fiber has mass at most `n−1` by the local
credit contradiction used in `CrossFamily.pairCornerExact`. The
far fiber has mass at most `n+3` by `corner_far_mass`. At each
site with count `c`, the doubled ceiling contribution is at most
`c+1`, with one unit saved at each zero. Thus across this pair

    2(L_a + L_b) ≤ (n−1)+(n+3) + 2n − 8 = 4n−6.

The six disjoint omitted pairs from `CycleMatch.matched` save
at least 18 altogether. All other omitted near and far fibers have
ceiling mass at most `n` since `k≥4`. This covers the three scalar
cases with a guaranteed pile of 37, where `e≤16`. The remaining
cases in this balanced cyclic analysis are `(k,e,Z)=(5,11,33),
(7,14,29),(7,15,33)`. This deduction uses the previously stated
rotation hypotheses, the formally checked route and an informal
matching and counting argument. The finite arithmetic implication
is replayed in `corner_grid.py`.

## Splitting the corner pile closes the remaining scalar cases

The rotated-core step needs the chosen active far vertex to have an
edge to each deleted far vertex. In particular the argument applies
when the right far layer is a clique. The cyclic incidence and core
hypotheses still apply at the chosen root.

The four sites `(y,b),(y,a),(x,b),(x,a)` of a matching square
can solve the product target with only 28 at `(u,w)`. Move
14 pebbles to `(y,w)`. Spend two there to start the path
`(y,b),(y,a),(x,a),(r,a)`. One donated pebble at each of the first
three sites combines with its initial pebble to send one onward.
Spend the other twelve at `(y,w)` to put six at `(x,w)`.
Use two of those to start the path through the occupied `(x,b)`
to `(r,b)`. Use the remaining four to deliver another pebble to
`(r,b)` through `(r,w)`. Combine those two arrivals and send one
to `(r,a)`. The two arrivals at `(r,a)` solve `(r,t)`.

This replaces the triple in the preceding count by the full
matching square, with the same eight disjoint stock sets per
right pair. Since every remaining pile bound is at least 29,
the same ceiling estimate and saving of 18 cover all six cases.
One can also bypass the earlier case table. Outside the rotation
budget, the centered mass bounds give either a pile of at least
28 with excess at most 18, or a pile of at least 48 with excess
at most 22 and at least six credits. In the latter case
`corner_block` forces all eight left near sites to be empty in
each of the six deleted right near fibers. Each of those fibers
has mass at most 17 since it touches a deleted far vertex, so
its ceiling mass is at most 13. This saves at least 30 from the
near fibers alone. Thus the rooted product argument closes
at order 18 in both factors with the cyclic matchings and
rotatable retained core just specified. For a family where each
root is either of this type or has codegree two, the established
codegree-two partner theorem covers the other roots and the
singleton lower bound gives equality.

`corner_grid.py` exactly replays the 12 batches of moves and
checks the scalar alternatives over 1,222 integer mass profiles.
`CrossSquareStock.lean` formally checks the 28-pebble route with
pinned Lean, warnings fatal and the standard axioms. The full graph
deduction remains informal.

## Two disjoint triples need only eight at the corner

For a fixed right pair, two fully occupied matching triples
`(y,b),(y,a),(x,a)` suffice when the corner holds eight. Spend four
per triple by sending two pebbles to `(y,w)`, then one through
each of its three occupied sites and onward to `(r,a)`. The two
arrivals can be combined. Distinct matching edges supply disjoint
triples, and a solved target is forbidden, so at most one of the
eight triples is full. This forces at least seven zero entries,
and `2(L_a+L_b)≤4n−5` still implies the same three-unit saving.
The same `corner_grid.py` replay checks the two routes together.
`CrossSquareCharge.lean` formally verifies the ceiling estimates
with eight holes or at most one full triple, and the order-18
scalar alternatives. All five theorems passed pinned Lean with
warnings fatal and the standard axioms.
`CrossSplitStock.lean` formally verifies the separate four-pebble
delivery and the combined eight-pebble route under the same gate.
