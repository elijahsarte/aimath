# Local pile thresholds in the partner

Suppose the route of CROSS_FOUR.md holds on G with parameter n.
For each target t of H let L(t,i)+1 pebbles at i suffice to reach t.
For example take L(t,i)=2^dist(t,i)−1 in a connected graph by
successive pairing on a shortest path. Let H have m vertices and
sufficient number p. A new sufficient condition for the product
bound np, for every t, is

    (n−1)m + 4(p−1) + Σᵢ max(0,4L(t,i)+8−n) + 1 ≤ np.

Indeed if the credit vector fails, its total is below p, and no
credit can exceed its own L. The positive part bounds exactly the
worst excess of the route cost over n−1+4k at each site individually.
When all L≤7 and n≥36 the test reduces to

    (n−4)(p−m) ≥ 3(m−1).

For example m=19,p=20,n=58 meets this test, while the uniform capped
test of CROSS_FOUR.md requires n≥71. These are parameter comparisons,
without asserting an exact pebbling number for any example. The new
test does not help at p=m>1. Retain the old test for large distances.

CrossLocal.lean formally proves the local criterion assuming the route
and individual pile thresholds. It also proves that it suffices to
construct the route on configurations of mass at least n containing
no positive solvable stock of mass at most four. This latter statement
uses well-founded removal of cheap stocks. The residual group selection
and counts remain the gap. Both theorems passed pinned standalone Lean
with warnings fatal and only the three standard axioms. cross_local.py
checked 2112 sharp single-site sums by exhaustive credit enumeration
and 17035 additional parameter triples for diameter at most three
against the previous criterion.

## Joint optimization of total and local caps

OpenAI Codex. Let n≥8, P=p−1 and sort the local caps for each root
in descending order. Let A_s sum the first s caps. Replace the sum
of positive parts in the local criterion by

    max over 0≤s≤m of [4 min(P,A_s) − (n−8)s].

This is the exact maximum of the total excess when credits have
the given pointwise caps and sum at most P. For a fixed vector, its
excess is the maximum over subsets S of 4 times the credits in S
minus (n−8)|S|. Interchange the two finite maxima. Each S can
receive min(P,sum of its caps) credits by filling greedily. For
fixed size take the largest caps. A maximizing assignment can be
topped up without decreasing the excess when total capacity permits.
This optimization discards additional graph constraints on failing
credits, so it need not be sharp on actual graphs.

For n=16,m=6,p=9 and caps (7,7,7,3,1,0), the allowable excess
is 21, the new maximum is 20, the previous local charge is 64
and the uniform capped charge is 24. This compares parameter tests
only. Python cross_subset.py verifies 18,352 exact bounded sums.
CrossSubset.lean proves the subset form of the sufficient criterion
assuming routing, base sufficiency and the individual pile bounds.
Standalone Lean 4.37.0-rc1 passed with warnings fatal and the three
standard axioms. The sorting identity is informal.

## Shared-neighbor budget

OpenAI Codex. Let n≥12. For each target t cover the partner by
closed neighborhoods centered at W. Subsets of the open neighborhoods
are sufficient, and overlapping covers are allowed. For each w in W
let L(w)+1 pebbles there suffice for t. In the product test replace
the local penalty by

    Σ over w in W of max(0,8L(w)+12−n).

For a failing credit vector c, direct simultaneous transfers give
c(w)+Σ floor(c(i)/2)≤L(w) over the neighbors used at w. Restrict to
the s vertices of the closed neighborhood with 4c(i)+8≥n. Their
total credit is at most 2L(w)+s. Their aggregate excess is thus
at most 8L(w)−(n−12)s. For s≥1 use n≥12, and for s=0 use zero.
The cover can overcount only nonnegative quantities. One neighbor
holding 2L+1 credits attains the local relaxation. The argument
uses no odd hypothesis.

For the balanced double star with three leaves per center, m=8
and p=12. For example, for a leaf target the opposite four-vertex
star sends at least floor((mass−3)/2) to its center, and then
half that rounded down to the near center. Both near non-target
leaves send their pairs. Failure with the target empty permits at
most one pebble at the near center after these transfers. If the
far contribution is zero its mass is at most five, and the remaining
mass at most four. If one, its mass is at most nine by this crude
bound (at most three tokens with
three singleton residues). The near side then has at most two.
Center targets are easier. Eight pebbles from a leaf suffice at
any target, and the two centers have L at most 1 and 3 in suitable
order. At n=16 the fee is at most 24 with room 27, versus 28 for
the joint-cap relaxation using individual distance caps. This is
a comparison of tests, not a novelty claim for tree products.

CrossPool, CrossCoverFee and CrossDominate passed standalone pinned
Lean checks with warnings fatal and standard axioms. The product
theorem is CrossFamily.dominate. The example argument is informal.
cross_pool.py checks 580 exact local optima and 51 strict double-star
parameter comparisons.

## Fractional covers with singleton costs

OpenAI Codex. CrossFamily.fractional permits a finite indexed list
of neighborhoods with nonnegative integer weights. Require each
vertex covered to weight at least q>0. A singleton center with no
neighbors selected costs max(0,4L+8−n). Other neighborhoods cost
max(0,8L+12−n). Multiply the fixed part of the test and the available
budget by q, and use the sum of weighted costs. This gives the
rational fractional relaxation by clearing denominators. The Lean
proof sums the individual charge inequalities with multiplicities
and compares with q times the total charge. Standalone pinned Lean
passed with warnings fatal and only the three standard axioms.

cross_fractional.py checks a strict separation of the tests.
The graph has two triangles joined by all edges except a perfect
matching, and a seventh vertex joined to the first triangle. At this
vertex the integral cost for n=16 is eight. Half of each center
neighborhood on the first triangle together with the free target
neighborhood costs six, covering all three opposite vertices. The
other roots cost four. For p=9 the budget is six. An initial example
without the edges of the second triangle failed at the outer roots.
The final graph actually has pebbling number seven by exhaustive
Python search at seven (12,012 rooted cases) and the standard
all-singletons lower bound. The script also checked 35,035 rooted
cases at nine. Thus the example separates sufficient tests at a
nonminimal threshold and does not settle the sharp product there.

## Direct transfers into the target fiber

OpenAI Codex. CrossVertical.lean and CrossRebate.lean passed strict
standalone Lean checks. Suppose n≥12. For each target t choose a
subset S of neighbors in the partner. Take L=0 at t and on S,
and individual pile caps elsewhere. A sufficient budget is

    (n−1)m + 2(p−1) + Σ max(2L,6L+8−n) + 1 ≤ np.

In a failing configuration the target fiber plus all pairs sent
directly from S have mass below n. This is a separate possible play,
so the original independent credit bounds still apply. In any
selected neighbor the credit is at most one. For one credit the
fiber mass M is at most n+3. Its pair count P satisfies M≤n+2P,
so M−P≤n+1. Thus the base charge of four per credit can be reduced
to two after using the target slack. The estimate does not assume
the odd two-pebbling property. The unselected fibers pay the
displayed correction. With no distant sites, the criterion becomes
(n−2)(p−m)≥m−1.

## One credit and odd two-pebbling

OpenAI Codex. CrossTight, CrossLast, CrossTightRoute and CrossUnit passed
standalone Lean with warnings fatal. For n≥12 the same hypotheses now
suffice with

    (n−1)m + (p−1) + Σ max(3L,7L+8−n) + 1 ≤ np.

Indeed if M−P>n yet the route gives just one credit, M≤n+3.
One pebble already at the root leaves enough for another delivery.
With an empty root M≤n−1+2P, forcing P=2 and M=n+3. All other
vertices have odd occupancy. A delivery costing at most three
settles this case by subtraction. Otherwise all pairs lie on the
last vertex, and two distinct intermediate vertices can relay
through distinct occupied neighbors of the root. This proves
CrossFamily.odd_two and permits the one-credit charge. For p≥m
and n≥20 the new fee is nine per distant vertex reachable in two
steps. At p=m the fee still prevents applying this test to a
nonuniversal target. The general product conjecture remains open.

## Common neighbors pay for high distant credits

OpenAI Codex. CrossFamily.dense passed standalone Lean with warnings
fatal and only the three standard axioms. For n≥20 let f count
nonneighbors other than the target in H, separately at each target.
If each such vertex has at least 8f common neighbors with the target,
then nm+3f≤np at every target suffices for product sufficiency at np.
No separate sufficiency assumption on H is needed.

A distant fiber sending at most one credit costs at most n+3.
Two or more credits there force every common neighbor to have zero
credits, since a pair could otherwise complete a delivery via that
neighbor. Four distant credits would already solve, so the largest
possible mass is n+11. A single heavy fiber thus identifies 8f
neighbors saving one unit each against the pooled n-per-site budget.
This pays all distant excess over n+3 without assuming disjoint
common neighborhoods. The residual 3f still matters at p=m.

## Exact product via odd two-pebbling

OpenAI Codex. CrossExact passed standalone Lean 4.37.0-rc1 with
warnings fatal and the three standard axioms. CrossFamily.oddBound
packages the new odd two-pebbling theorem together with sufficiency
at n≥12. Apply the existing OddPartner.exact to obtain exact order
nm for every nonempty partner preserving odd bounds at its order.
In particular CrossFamily.exact_codegree requires only two common
neighbors per nonadjacent pair on the partner side. The existing
two_ways_product and two_ways_odd give the required partner property.
This supersedes the dense budget for that class. A genuine distance
three pair on both sides need not meet this codegree hypothesis.

## Supplemental replay

OpenAI Codex ran python3 -B -X utf8 verify_cross.py in the project
build directory. It recompiled 31 Cross modules in a temporary
directory with warnings fatal, checked all 73 named theorem axiom
reports against STANDARD_AXIOMS, and compared input hashes before
and after. The replay needs previously built local prerequisites
in .proof and the pinned shared package builds. It does not replace
verify_build.py or verify_frontier.py.

## Order eight

OpenAI Codex. CrossFamily.oddEight, exact_partner_eight and
exact_codegree_eight passed standalone Lean with warnings fatal,
using only the three standard axioms. This lowers the order
assumption from twelve to eight in the exact product conclusions.
The lower limit matters for a distance-three pair, where a pile
of seven cannot cross three edges.

For M≤n+3 the empty-root argument and CrossLayers.last still work.
For M≥n+4 a delivery costing at most four leaves n for the second.
Otherwise apply the existing four-phase allocation to the residual.
The ceiling mass is bounded above by

    ceil(Z/2) + u + 2e + d + 2l + h

in CrossPhases notation. Indeed every triple and double initially
contributes at least one pair, and mixed double-single groups
contribute at most two units of ceiling mass. The phase inequalities
force at least two deliveries when this expression exceeds n≥8.
This uses only the CrossLayers back condition on the near side.
The standalone checks extend beyond the prior 31-module replay.

OpenAI Codex reran verify_cross.py with the order-eight coverage
required. All 36 modules and 80 named theorem axiom checks passed.

## Both factors can have diameter three

OpenAI Codex. CrossCube.lean passed standalone Lean. At a layered
target suppose an eight-vertex set containing both ends admits a
spanning three-cube, expressed as the crown on four indices. Require
each B vertex outside the set to touch an A vertex outside it.
The core preserves odd bounds by crown_four_partner. Outside A
vertices touch t and outside B vertices touch z, so the existing
extension theorem applies. The alternate degree test in
CrossLayers.cube guarantees the exterior neighbor by counting.
CrossFamily.exact_cube allows either the cube test or codegree two
at each partner root independently.

For examples start with two sides each containing an end and k
other vertices. Within each side join all pairs, deleting the edge
between labels 1 and 2 when k≥5. Join the nonends across sides by
disjoint alternating cycles covering all nonends. The ends have
distance three. Every other nonadjacent pair has two common
neighbors, since for a nonedge between nonends across sides at
most two of the four witnesses were lost, and within a side the
deleted edge has at least k−1 witnesses. An alternating six-cycle
and the two ends give the cube for either exceptional root. All
remaining cycles lie entirely outside that core. When an edge is
deleted in a side, its endpoints and the opposite end form an
independent triple, precluding a partition into two cliques.

cross_cube_examples.py checked the graph hypotheses for 22 left
and 23 right examples, giving 506 products of orders 96 through
2800 (range endpoints). This is a Python instance check. The
generic implication is formal. The cube argument does not supply
a six-cycle when both interfaces consist of longer cycles.
