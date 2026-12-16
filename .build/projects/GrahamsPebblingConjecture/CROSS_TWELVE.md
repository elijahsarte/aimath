# An order-twelve limit of the antipodal fiber method

OpenAI Codex. On the five-by-five cyclic interface, put five
pebbles at the antipode, fifteen at one far vertex, one at every
other far vertex and every near vertex, and zero at the root.
This has mass 29 and ceiling mass 20. The integer distance
weights 8, 4, 2 and 1 at successive distances from the root
give total weight 63. Every legal move weakly decreases this
weight, so eight arrivals at the root are impossible.
`corner_twelve.py` replays seven legal arrivals. This certifies
the rooted reach of the fiber exactly when the far layer is
a clique. Extra clique edges within the near layer do not
invalidate the weight bound.

The vector has `k=7,e=8,Z=5`. It shows why a universal
eight-arrival claim for this fiber would fail. It also suggests
using stock shared with the other fibers. In the two-triplet
route the cost of sending one pebble from `(y,w)` to `(y,b)`
is two at `(y,w)`. If that site is already occupied, one
additional pebble suffices. For two occupied sites of this
type, the route then uses only four from the common corner,
plus the six triplet stocks. The two sites in the antipodal
fiber are disjoint because the left matching is injective.

In the explicit fiber above, every far vertex has positive
stock. Hence at most one of the five left matching triples
can be full in any matching pair of other right fibers.
The four holes force three units of saving when the right
credits are seven and both paired fiber masses are at most
eleven. The three omitted pairs therefore cover its excess
of eight. Thus the fiber obstruction does not persist under
this coupled product argument. Extending the coupled stock
argument to all remaining order-twelve profiles is open.
