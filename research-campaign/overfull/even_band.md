# A linear range of extra missing pairs on even shores

OpenAI Codex. Informal theorem. Let n≥14 be even and k=n−2.
With one apex x and n tips simple among themselves, the degree
and odd-set bounds suffice for k-edge-colorability whenever the
number F of missing tip pairs satisfies

    F ≤ n + floor((n−14)/8).

This includes the first case beyond two_below.md and permits
an increasing excess. Write F=n+d with d≥0 and n≥8d+14.
Let tᵢ denote missing degree. As in two_below.md each tᵢ≥1.
Complete with y and c=n/2+d edges from each special vertex
to tips. The same odd-set calculation gives tᵢ≤c+1 and c<k.
Color the special edges as there. Every tip has tᵢ−1 extras,
and at least one color on xy is absent at all tips.

Let H count the leaves of the missing graph and put E=2d+H.
This is the sum of tᵢ−2 at tips of missing degree at least
three. There are at most E such tips with total missing
degree at most 3E and at most 2E extras.

## At least two leaves

Choose B as in two_below.md. Take a pair of leaves with
different missing neighbors if possible. Otherwise take all
r=H leaves with their common missing neighbor z. Insert high
centers of missing degree at least four in decreasing order.
Use the fan of fan.md. With first leaf of missing degree s,
j earlier neighbors of that leaf and center of missing degree
t, failure requires

    2(t+s)+(t−1)j ≤ 2(n+d),    n−1 ≤ t+s+j.

The second inequality already permits a saturated additional
leaf z. Subtraction gives (t−3)j≤2d+2. If j≥1 then t≤2d+5
and j≤2d+2, giving n−1≤2t+j≤6d+12, impossible. Thus only
a present pair with t+s≥n−1 can be a problem.

For such a pair the smaller endpoint degree s≥n/2−d−2
exceeds d+3. Every third tip has degree at most d+3 since
at most d+1 omissions avoid the pair. Consequently both
centers come first in the order and no other such pair
exists. If it exists, insert its edge first using an xy color.
The next first leaf of the same center is unaffected and the
reserved edge is counted normally from the second center on.
The argument allows later recoloring of that edge.

With different partners finish as in two_below.md. At the
marked pair of threes, 4j+8≤2F still gives k−2−j≥3.
With a common neighbor z, process it first among remaining
tips if present. Its first leaf reserves r colors and there
is no saturated additional leaf yet in its own fan. For
r≥3 the usual fan count with one possible saturated tip
suffices to finish. For r=2 insert all edges between
remaining threes first. Each first leaf then misses at least
k−2−(2d+3)≥4 colors, since at most E=2d+2 tips have
degree at least three in the missing graph, with at most
one additional earlier tip z. Finish with centers of missing
degree at most two, which have at most one extra.

## Fewer than two leaves

There are three distinct degree-two tips consecutive along
a path or triangle in the missing graph. Otherwise each such
tip would miss a non-degree-two tip, but n−H−E>H+3E.
Each of the three has just one extra, to x or y. Choose two
seeing the same special vertex, say x, as B.

If the two are adjacent in the missing graph each has one
remaining missing neighbor. If they are at distance two they
have a common missing neighbor. Thus each has at most one
private omission. At most four core tips miss a member of B.
Call them marked. At most two miss both, and if two do so
they are the only marked tips.

Insert all edges at marked tips and tips of missing degree
at least three first, from each center to still unprocessed
tips. At most E+4 centers are involved. A first leaf misses
at least k−(E+1)−(E+3)≥E+4 colors, since each tip has at
most E+1 extras. With l tip leaves, at most two additional
ones lack any reserve, giving at least E+4+max(0,l−3)
against at most l−1+(E+1) colored edges to leaves.

There remain at least n−2−E−4≥5 tips, each with at most
two nonneighbors and one extra at most. Every first leaf
now reserves two colors. If at most one marked tip misses
both B tips the usual bound 3+max(0,l−2)>l finishes.
Otherwise x reserves two colors and still has at least
c−2−2−2E≥1 edges to unprocessed tips. Indeed only two
marked tips exist, each costing at most one extra when its
missing degree is two. Use the reverse order of last_edge.md
ending at a tip seeing x. Before the last insertion the first
leaf misses at least four colors, sufficient even with two
saturated additional leaves. On the final edge either x is
a fan leaf, supplying two more colors, or its edge cannot
count, reducing the upper bound from l to l−1.

In each case balance the core. Use pair_switch.md for two
tips, since their special demands coincide and at most one
private omission occurs on each side. For larger B use the
clique split of two_below.md. Delete y and added ports.
The other values F<n are already covered by two_below.md.

Run python3 -B even_band.py. The exact checks include 1134
order and excess pairs through n=200 with d≤20, 83181
high-center bounds and 2268 path budgets. EvenBand.lean
passed six scalar implications on Lean 4.37.0-rc1 with
warnings as errors and only standard axioms. The graph
construction remains informal.
