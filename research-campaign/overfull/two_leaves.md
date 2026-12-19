# Two leaves with different neighbors in the missing graph

OpenAI Codex. Informal theorem for even n≥12 and k=n−1.
Suppose a simple shore with ports joined to an apex x passes
the degree and odd-set bounds and has kn/2 edges including
ports. Suppose two vertices a,b of missing degree one have
the same number of ports and have distinct partners in the
missing graph. Then a proper k-edge-coloring exists.
Here the two ends of an isolated missing edge qualify if
their port counts agree. This is a case without universal tips.

Apply the regular completion of minus_one.md, giving a second
special vertex y. Remove B={a,b} and call the other tips A.
All tips in A have at least one neighbor in B. At most two,
called marked tips, have only one. Each of x and y sends
the same number of edges to a as to b.

## The large missing degrees

Write tᵢ for missing degree, F for missing pairs and c for
total ports. We have F=c≤k. As in minus_one.md reserve
k−F colors on xy and use the rest for the special bipartite
edges of the core. Insert present edges from tips of missing
degree at least three in decreasing order of missing degree
to the still unprocessed tips, breaking ties in favor of
marked tips. The argument of MinusOne.lean still applies
since every tip reserves at least one color. Only a present
pair uv touching all F=k missing pairs can cause failure.

In that case tᵤ+tᵥ=k and each outside tip misses at most
two edges. Each special vertex has an outside neighbor by
the two odd-set tests of minus_one.md. Choose a distinct
outside neighbor for each one, using the completed graph
before deleting B. Reserve a common color at these neighbors
and uv, then fill the rest of the special edges. Indeed a
tip on uv has missing degree at most k−1. Restrictions to
the core retain the reservation. To justify the order, the
larger endpoint has degree at least six. It belongs to every
cover by two tips. If the smaller has degree at least two,
its missing neighbors force it as well. If it has degree
one, the larger endpoint has just one present neighbor,
again giving uniqueness. Begin with the larger endpoint
and this edge. No other first leaf is affected at its step
because the first edge is incident to the current center.
The larger endpoint is strictly largest or tied with the
other endpoint only.

## Finishing at degrees one and two

Add edges between remaining degree-two tips before any
edges to remaining degree-one tips. Process the edge
between two marked degree-two tips first if it is present.
It cannot fail. If j earlier tips were adjacent to its
first leaf, that leaf still misses k−2−j colors. We have
3j≤2k−4 by the total missing degree budget. Since k≥11
this implies k−2−j≥3. Each other tip leaf misses at
least one color. Thus at least l+2 colors are needed for
l tip leaves, with at most l+1 available at the center.

All other degree-two pairs have an unmarked endpoint.
Use it as first leaf since it reserves two colors and misses
one more. The same contradiction works. Finally use each
remaining degree-one tip as center for edges to other low
tips. Every first leaf misses at least two colors and there
are at most l colors available for l tip leaves.

Balance the core coloring and apply pair_switch.md. At
the two special vertices pair all demands locally. When
a,b are adjacent in the missing graph the core requirements
are identical on both sides. Otherwise only the two marked
tips have unequal demands, differing by one with opposite
signs. Thus the open trail, if present, has opposite
terminals. This gives the prescribed split unconditionally
in these cases.

Run python3 -B two_leaves.py. Through k=101 the exact scalar
checks give 1687 marked insertion budgets and 1265 potential
cover tuples. Independently testing the last orientation step
on all loopless multigraphs with four labeled vertices and at
most six edges gives 1489 feasible demand patterns with at most
one terminal of either sign. No Lean graph claim.
