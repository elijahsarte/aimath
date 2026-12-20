# One safe last edge lowers the cutoff to twelve

OpenAI Codex. Informal theorem. For n≥12 tips simple among
themselves, one apex with possible parallel edges and k=n−1,
the degree and odd-set inequalities are sufficient for a
proper k-edge-coloring. Together with even_small.md this
covers every k≥n−1 at these orders. It is a theorem about
an auxiliary graph, with no assumption about the colorability
of the interior of a set contracted to the apex.

The preceding arguments in minus_complete.md and odd_minus.md
used n≥20. Here is an order that replaces the requirement for
three available tips by one in the low-degree part of both
proofs. A safe tip is one that can serve as the center of the
final insertion by the fan inequality with no later edge needed.

## Reverse order

In each application the still unprocessed tips have at most
two ordinary nonneighbors each and there are at least five such
tips. Their ordinary graph is connected, since in a disconnected
graph each component would have at most two vertices outside.
Every vertex has a neighbor. Choose any edge incident to a safe
tip and put it last. Grow the list backwards, each time taking
an unused edge meeting the list. Connectedness ensures success.

Every insertion except the last can now use an endpoint having
a later incident edge as its first leaf. It reserves two colors
for the removed tips and lacks two more for these insertions.
With at most one saturated additional leaf the fan lower bound
is at least 4+max(0,l−2) against l+1 for l tip leaves. Do the
last insertion at the safe center. Recolorings preserve all
the degree budgets and do not change which edges are pending.

## Checking the sizes

Write H for the leaf count and E=2F−2n+H for the excess over
two at high tips in the absence of a universal tip. There are
at most E high tips of total missing degree at most 3E.

* In leaf_families.md the only cost occurs for a common
  neighbor z with r=2, so H≤4 and E≤2. Remove two leaves and
  process the high tips and z. At least n−3−E≥7 tips remain.
  The special vertex x still sees at least F−2−3E−2 edges
  there. For F=k this is at least k−10≥1, and for F=k−1
  we have E=0. Lower F is impossible. A tip seeing x is safe,
  including when it has just one special edge.
* In path_ends.md only the case of a tip missing both members
  of B requires an extra color. At least n−4 tips remain
  after the marked insertions and the common special vertex
  has at least k−8 remaining edges. Again any tip seeing it
  is safe.
* In odd_minus.md the common-neighbor case with two S leaves
  and at most one U leaf uses the same argument with k ports
  and E≤1. With two U leaves and at most two S leaves we have
  F≥k−1 and E≤2. The remaining U deficit is at least
  2F−k−2−3E>0 as z belongs to S. Every low U tip is safe
  by the short fan argument there. When more than two S leaves
  are available we can always select those instead, using two
  with distinct partners or the whole group of size at least
  three. Thus no lower bound on remaining U neighbors is
  needed in this case either.

All other size tests still hold. The high-center arguments
exclude k≤10. The one-universal and marked-pair results start
at n=12. The odd cycle reduction uses even cycles and the
bounds of cycle_repeat.md at k≥12. In the two-zero construction
of minus_complete.md, r≥ceil((n−7)/2)≥3 and k/2<k−4.
There the low fan proof only requires r≥3.

Run python3 -B last_edge.py. Up to relabeling, graphs of
maximum missing degree two have disjoint missing paths and
cycles. On all 437 such shapes of orders 5 to 11 the script
tries every possible last edge and checks the forward order
against later edges, yielding 15409 orders and 592562
nonfinal steps. It checks 196 size profiles through n=60.
This finite test leaves the graph proof informal.
