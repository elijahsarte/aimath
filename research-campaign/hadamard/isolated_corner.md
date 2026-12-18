# Isolated rows force the opposite neighbor signs

OpenAI Codex. Informal consequence of corner_transfer.md, with
exact Python checks. At profile 14 the exceptional row of degree
zero has label two. More generally, for such a row i and its sign
vector w, the identity AZ−ZB gives

    Bw = 2·1 − v.

Thus vertex j in the opposite graph needs exactly (bⱼ+2−vⱼ)/2
positive neighbors, all others negative, according to w. If both
axes have isolated vertices apply the condition separately to
each one. This is directly testable from paired_corner.py because
all signs of the isolated row and every opposite degree are known.

## Graphical test with a prescribed exceptional subgraph

Subtract the prescribed positive and negative neighbor counts from
the five exceptional vertices for their already placed internal
edges, forbidding any additional edge among them. Check three
separate graphs for the remaining demands. Use one graph for each
constant sign and one bipartite graph between opposite signs. Their
potential edge sets are disjoint and the tests are exact for this
single sign partition.

For each graph process exceptional vertices first and join a
vertex to the required number of allowed vertices having highest
remaining demands. In the bipartite case process only one part,
placing its exceptional vertices first. To justify the greedy
step, suppose the current vertex a uses b instead of c with
residual degree of c at least that of b in the unprocessed
graph. There is a vertex d distinct from a,b,c joined to c and
not b. Indeed delete the possible edge bc for this comparison
and note that b still has a as an extra neighbor. Replace ab,cd
by ac,bd. While processing an exceptional vertex both b and c
are ordinary, so the substitution respects the prohibition.
In the unrestricted stage all remaining edges of the appropriate
kind are allowed. The same argument works between parts since
b and c are then on the same side. After finishing the bipartite
part verify all demands on the other side have vanished.

Run python3 -B isolated_audit.py to compare the greedy decisions
on 2,000 internal and 50,625 bipartite degree tuples against direct
edge-subset generation on smaller graphs.

## Consequences at profile 14

Run python3 -B isolated_corner.py. The imposed degree splits for
the isolated row reduce 80,922 paired fills to 35,937. Imposing the
opposite-axis condition too leaves 35,280. However all 30,184 fills
previously passing the simultaneous adjacency equations survive.
This independent graphical test alone gives no further reduction.

There is an additional constraint on the choices inside those
equations. An ordinary vertex of degree one needs exactly one
positive neighbor, so it cannot be selected as a neighbor by an
exceptional vertex with negative sign in any isolated row. Remove
all such forbidden choices before building each digit domain.
Run python3 -B isolated_filter.py. This intersection leaves 22,215
paired fills across 23 types, removing 7,969 further fills.

## Combining with prescribed leaf counts

At every exceptional vertex the number of adjacent ordinary leaves
is specified by the saved row list. Use the restricted row domains
of corner_leaves.py. If an isolated exceptional column gives that
vertex a negative sign then any positive leaf requirement there
is impossible. On the opposite graph retain the analogous mask
deletion in every column domain before testing compatibility.
Require both graphical tests as well.

Run python3 -B isolated_leaves.py. The number of passing lists at
profile 9 stays at 16,471, before requiring the separate centered
Gram condition. The profile 14 count drops from 3,871 to 3,497.

The profile 14 replay python3 -B isolated_removed.py reconstructs
all 374 rejected lists. They represented 1,492 fixed assignments
and 1,931,059,092 unpruned recursive outputs in the earlier cell
count, without assuming disjointness from other price screens.
