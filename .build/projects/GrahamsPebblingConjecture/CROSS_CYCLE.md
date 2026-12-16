# A four-vertex core for long cyclic interfaces

OpenAI Codex. Informal rooted theorem. Let G be CrossFamily of order
n≥8. In H of order m=2b+2 take the partition t,z,A,B, with A,B of
size b. Assume every A touches t, every B touches z, and B_i touches
A_i and A_(i+1) modulo b. Assume B_0 touches all other B vertices.
Additional edges are harmless. Suppose

    b≥14,  n+b≥34,  n+2b≥64.

Then nm pebbles suffice at (r,t) for every r. In particular the
examples of cross_cube_examples.py with single cycles of lengths
2a and 2b, a,b≥16, have product pebbling number exactly nm.
At either end of the right graph rotate labels to put a universal
B vertex first and reverse cyclic direction when necessary. Other
roots have codegree two, so use two_ways_product there. The
all-but-target singleton configuration supplies the lower bound.

## Proof

Suppose the product fails. Give a fiber of mass M the cost
L=sum ceil(D(x)/2). If deleting fibers leaves a rooted TwoWays
subgraph and each deleted vertex has a neighbor retained, then

    sum over deleted vertices of (L−n) > 0.

Indeed moving every available pair into the retained subgraph
loses exactly L per deleted fiber. CrossFamily.oddBoundEight and
two_ways_product solve the remaining product if this inequality
fails. This is the omitted-layer argument used in ExteriorTransfer.

First delete only z. The remaining B vertices have two routes
through A, so L_z=n+e for e>0. Its fiber delivers at least two
credits at r by odd two-pebbling. Take k to be the larger of two
and the credit count from CrossFamily.route. Then

    n+2e ≤ M_z ≤ max(n−1+4k,7+8k),   2≤k≤7.

The first bound counts at most n odd sites. The last follows
from the three-edge route to t. Credits from different fibers
can be used together by independent_fiber_delivery.

Now keep only t,A_0,A_1,B_0. This is again TwoWays at t. Deleted
A vertices can send to t, and every other deleted vertex to B_0.
A deleted B vertex is active if L≥n, heavy if L>n and low if L<n.
Every active fiber can supply a credit. Consequently each adjacent
A fiber has L≤n−1. Otherwise send one credit from z to that B
using two of k, combine with the B credit to send one to A and
combine with the A credit to solve. All A fibers satisfy L≤n
by odd two-pebbling alone.

Let paid count deleted A vertices adjacent to active B vertices.
Then paid≥active−1, since i maps to i except for i=1. Heavy
B vertices have disjoint A neighborhoods, since each can send
a credit to any incident A. Hence twice their number is at most b.
Assign each heavy B a distinct paid A, using i for i≥2 and 2 for
i=1. By gateway_charge the costs of each assigned pair sum to at
most 2n. Thus total savings at deleted A and B vertices are at least

    low + paid − heavy.

If k≥4 there are no heavy B vertices, since two credits from z
plus two local credits at B suffice. If k≥6 even one local credit
suffices, so all deleted B vertices are low. For k≤3 the savings
are at least b−2−floor(b/2), for k=4,5 at least b−2, and for
k=6,7 at least b−1. In all three cases the displayed mass bounds
give e at most the savings. This contradicts the deletion inequality.

## Verification boundary

CrossCycleBudget.lean verifies the final scalar implication with
warnings fatal and standard axioms. The graph argument is informal.
cross_cycle_budget.py checked 262,136 active subsets for b=4 through
18 and 57,726 scalar triples in the stated regime. The smallest
single-cycle products and arbitrary sparse interfaces remain open
by this route.

## Formal graph reduction

OpenAI Codex. CrossOmit, CrossCycleFuel, CrossSavingsSum and CrossLong
passed standalone Lean 4.37.0-rc1 with warnings fatal and standard
axioms. CrossFamily.long proves the rooted result for LongInterface.
This supersedes the earlier verification boundary for the graph
argument. In the theorem A and B are the deleted portions of the
two layers, W is the full near layer, and b is B.card+1. The two
CrossCore fields require a retained neighbor per omitted vertex and
TwoWays inside each retained graph. The expansion hypothesis asks
for |X|≤|Y|+1 whenever Y contains all deleted near neighbors of X.
The proof allows any graph with these properties. The translation
from a cyclic labeling to these hypotheses remains informal.

## Matching criterion

OpenAI Codex. CrossCycleCore, CrossCycleKeep and CrossCycleMatch
passed strict standalone Lean. CycleMatch.solve now constructs
both core witnesses and proves expansion from an injective assignment.
The required data are the two layers, b adjacent to every other
far-layer vertex, its two distinct neighbors a,d in the near layer,
a near neighbor outside {a,d} for every other far-layer vertex,
and a matching of those other vertices into the near layer avoiding
a. The matching may use d once. Near layer size cannot exceed far
layer size. For the cyclic example take b=B_0, a=A_0, d=A_1
and match B_i to A_i. This specialization by indices is informal.

## Spacing improves the range

OpenAI Codex. CrossSpacing, CrossSpread, CrossSpaced and
CrossShortCycle passed standalone Lean with warnings fatal and
standard axioms. CycleMatch.short adds the assumption that every
near vertex has at most two far neighbors in the interface.
It needs only b≥11 and n+2b≥50 in addition to n≥8. In particular
the balanced cyclic example now works from 12 nonends per side.

If a heavy deleted B vertex shares an A neighbor with a distinct
active deleted B vertex, spend two z credits activating the latter.
Each now sends one to the common neighbor, which solves. Hence
at a near vertex the number of incident active sites plus incident
heavy sites is at most two. Each of these sites touches at least
two near vertices. Counting incidences twice for heavy vertices gives
active+heavy≤paid+2, where two is the number of retained A vertices.
For k≥4 even a B vertex without credits can send one to A with
help from z. Thus all deleted B neighbors in deleted A are paid,
giving paid≥b−2 by expansion. These sharpened savings yield the
new thresholds by cycle_paid. The generic implication is formal.

OpenAI Codex reran the strict supplemental audit with the long-interface
results required. All 49 modules and 100 theorem axiom checks passed.
The standalone exact Python gate also exited successfully. The full
build reached kernel verification of IntegerFlowCuts before the
workspace interruption. That invocation has no completed audit record.

## Eleven nonends per side

OpenAI Codex. When the farthest fiber supplies at least four credits,
two distinct active B sites cannot share a near neighbor. Spend two
credits to support each, then move both arrivals from their common
neighbor. Thus at most half the B sites are active in this regime.
Using this bound in the middle budget case gives b≥9, n+2b≥36 and
n+4b≥68. For n=2b+2 the smallest b covered is eleven.

CrossSharperBudget, CrossSharper, CrossSharperCycle and CrossCyclicExact
passed standalone Lean with warnings fatal and only standard axioms.
The exact product theorems accept either codegree two or the explicit
cyclic matching criterion at each partner target. sharper_budget.py
checked 3,569,536 scalar parameter cases. This finite replay is
separate from the Lean proof.

## Antipodal concentration and ten nonends

OpenAI Codex. CrossLayers.centered strengthens the four-phase route.
With M pebbles, a pile Z at the distinguished last vertex, and k
deliveries, it retains the original bound and proves either

    M ≤ n−1+4k   or   2M ≤ Z+7+8k.

The first three phases give the first inequality. In the last phase
each pebble outside the last vertex increases the final fuel savings
by at least its own cost in the mass count. Extracting a cheap
delivery preserves the second inequality because it costs at most
four, and the coefficient of M there is two.

CrossFamily.cornerExact proves rooted product sufficiency for
layered targets in both factors under the interface conditions
of CrossFamily.spaced, with n≥22, b≥10, and at least three vertices
in the left near layer. It uses neither of the previous combined
order thresholds. If k≥6 then every omitted far fiber has mass below
n and every omitted near fiber touching it also has mass below n.
When their one-unit savings do not suffice, the concentration bound
forces at least 48 pebbles at the product antipode. A single pebble
in the rectangle of the two near layers then closes a six-step route.
The empty rectangle increases the savings in the omitted near fibers
to at least two each. These results passed standalone Lean with
warnings fatal and the three standard axioms.

CrossCornerCycle.lean applies the rooted theorem at every target
pair. It handles codegree-two roots by the existing TwoWays result,
including the swapped product when the left root has codegree two.
CrossFamily.exact_corner_cycle gives the exact pebbling number
under the stated local partition and matching hypotheses. Standalone
Lean passed with warnings fatal and standard axioms.

OpenAI Codex completed the restarted full gate with
python3 -X utf8 .build/projects/GrahamsPebblingConjecture/verify_build.py.
It exited zero after checking 36 base modules, 174 named results,
31 support-six plans, 309 antipodal plans and source integrity.
The Cross extensions have separate standalone and supplemental checks.

## Nine nonends by matching two occupied sites

OpenAI Codex. CrossFamily.exact_pair_corner_cycle passed direct
warnings-fatal Lean with standard axioms. For the balanced cyclic
example it lowers the threshold to nine nonends per side.

If the earlier losses do not absorb the excess in the farthest
fiber, the concentration bound forces at least 40 pebbles on the
antipode. Along a six-step path, a pebble at step three saves
eight from the initial requirement of 64 and one at step four
saves sixteen. Thus, for a far vertex b and its matched near
neighbor a, the two fibers cannot both occupy any given vertex
of the left near layer. The near fiber has mass below n. The
far fiber has mass at most n+3 by the four-per-credit route,
since two local credits together with the farthest fiber would
solve. With at least nine left near vertices, the two ceiling
masses sum to at most 2n−4. The layer matching supplies at least
b−2 disjoint pairs. The total four-unit savings settle the
remaining case. The exact scalar script checked 82 exceptional
cases over 34 finite parameter triples.

OpenAI Codex completed the expanded verify_cross.py replay. It
recompiled 67 Cross modules, verified the axiom reports for all
128 named theorems, and passed the source integrity check.
