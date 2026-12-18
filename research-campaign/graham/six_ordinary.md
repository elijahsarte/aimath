# Closing the ordinary exit at six holes

OpenAI Codex. Informal proof, pending independent audit. Keep the
notation and conclusions of six_cut.md. Only B among the empty exits
can border U. Put V equal to the occupied vertices reachable from any
of the seven donors without visiting b. Thus V includes all indicated
far intermediates. It need not be connected. The only possible
boundary vertices of V are b, g1, g2, B.

## A second way to B forces incompatible cuts

Fix group one and w as the four available injections. Work on V with
unit transit capacities, injecting after transit as in twin_bypass.md.
Allow three terminal arrivals, one each at b, g2 and B, stopping on
first arrival. The ordinary edges have capacity four, so a cut below
three uses only injections, transit edges or sink arcs. A full flow
solves. The b arrival uses its spare to supplement the B arrival.
The g2 arrival supplements the three reserved direct group-two pairs.

Suppose B can be reached from one of these four sources through V.
A cut of capacity at most two must remove w's injection or the b sink
arc since w can go directly to b. At least one group-one injection
survives. It has disjoint transit paths to b and g2 by its two
alternatives. Thus the total cost in transit, b and g2 arcs is at
least two. Some cut edge must also affect the assumed B path.
The only possibility is the b sink arc and one transit vertex.
That vertex must be c by w's path to g2. It cuts every path
from these four sources to B through V.

In particular w itself reaches B through V by starting via c
and following the suffix of the assumed path. Interchanging the
groups therefore gives the same conclusion with d. A simple
w-to-B path through V must contain both c and d, yet w can
start directly at the later one and skip the earlier. This is
impossible. Starting with group two works identically. Hence
B does not border V.

## No escape from an exceptional gateway

Neither g1 nor g2 can reach r or B along a path with occupied
interior avoiding b. Indeed any interior site in V would give
access from V to r or B, already excluded. Send two direct
pairs to the starting gateway and follow the path. The last
donor of that group transfers to the other exceptional gateway
via its intermediate in V, combining with the three direct
receipts there. For a path ending at B use w and b's spare for
the other B arrival. All resources are disjoint.

## A base test forces three paths

Keep only the three group-one pairs and all original spares.
This has n pebbles and solves on the base graph. Trace one
delivery back to original pairs with the spare convention of
six_cut.md. Truncate at any earlier arrival at r or pair at
an exit. A path from a source before its first binary join
stays in U. Thus a first join is possible at B, g1, g2 or an
occupied site. An arrival at B before any join must have passed
through b. Two such arrivals cannot both use b's spare.

Here is a direct way to account for all joins. Every ancestral
path to r must visit b. Otherwise it must leave V through an
exceptional gateway, consuming a join. The suffix after the last
such gateway cannot reach r or B on spares by the preceding
paragraph. A further join at e1 or e2 would require an independent
arrival there from U, impossible since neither borders U and
the first join already used two pairs. More explicitly the only
remaining leaf could reach either exit before a join only via an
occupied neighbor in U. A join at B would still require an
occupied suffix to B from the last gateway. A join on an occupied
vertex along a suffix does not change the underlying walk on
occupied sites. This excludes all paths avoiding b.

Consequently the two inputs to the final exit join must each
come through b. Each uses an output there. They cannot share
one output since pebbling moves never split a unit. Two outputs
require four units at b including at most one spare. One can
assume no directed cycles in the move counts by deleting cycles
and executing the remaining acyclic counts in topological order.
Thus all three pairs must reach b separately without a prior
join, using disjoint transit spares. This gives three unit flows
from the group-one injections to b through V.

## Insert w

Use the same network with b capacity three, g2 capacity one and
no B sink. A cut below four cannot remove the b sink arc, since
it must also stop a group-one path to g2. Keeping the b arc
requires cutting w's direct injection, plus at least three other
edges by the three flows just obtained. Thus four units route.
Three receipts at b with its spare solve via B, while the
fourth receipt and three reserved direct units solve via g2.

This eliminates the last h=6 pattern in the two-alternative
argument. The conclusion depends on the preceding informal
reductions six_shared.md, six_dense.md, six_bypass.md and
six_cut.md. SixOrdinary.lean checks the cut arithmetic, ordering,
join and saturation lemmas only. Exact six_ordinary.py checks
the cut relaxations, packet counts and 2,660 ordered index pairs.
The network construction and ancestry proof remain informal.
