# A depth-three prism criterion at small excess

OpenAI Codex. Informal theorem. Suppose G has order n and p=n+g
suffices. Fix a root of eccentricity three. For every depth-three
site assume there are d internally vertex-disjoint shortest paths to
the root, with d≥2 and d+g≥4. Then 2p pebbles suffice in the prism
for that target. In particular four paths handle g=0.

Use prism_two_test in FiberRemainders.lean. We need two deliveries
from D(x)=max(0,2a(x)−1) when Σa=p+1. Its ceiling mass is p+1,
and its actual mass is p+g+h+2 for h empty sites. An occupied root
gives a spare delivery immediately. Otherwise h≥1. The adaptive
capacity theorem in gateway_capacity.md has K=0 by disjointness,
so an inward solution exists. Choose an inward packet of minimum
price m. If m≤g+h+2 then p remain for the second delivery.

The binary ancestry tree has height at most three, so m≤8. For m>4
there is a deepest source sending a pair. Each of its d paths must
have an internal vacancy since a pair and two occupied sites cost
only four. Therefore h≥d+1. At m=8 the ancestry tree is full and
every initial packet pebble is at depth three. Consider one used
gateway at depth two. It must be empty, since an initial pebble
would replace an entire subtree. Every first neighbor of this gateway
must also be empty, since four input pebbles make two at the gateway
and could combine with a first neighbor's pebble to solve for five.
If h=d+1 then every hole except the root lies on one of the d paths
from the chosen source, with just one on each. The used gateway is
therefore on such a path and so is an empty first neighbor, a
contradiction. Thus h≥d+2 at cost eight.

These inequalities imply m≤g+h+2 with the sole possible exception
m=4, g=0, h=1. Here every nonroot site is occupied and D has exactly
two pairs after retaining one pebble per site. A pair at depth one or
two would give a packet of price at most three. Both pairs therefore
start at depth three. Choose a shortest path for the first. Its two
internal vertices meet at most two of the second pair's four paths.
Choose a disjoint interior for the second, also when both pairs come
from the same site. Both deliveries can use the occupied interiors.

This last exception is necessary for the single-packet strategy.
On four paths of length three joining two common endpoints, put five
at the far end and one at each internal vertex. The inward price is
four and the budget is three at p=n. Two independent packets work.
disjoint_prices.py tests the inward price on equal-length paths with
a common source. It uses stock at the first neighbor before buying
from the gateway, and stock at the gateway before buying from the
far end, minimizing cost on each path. Each first neighbor has only
one gateway. The experiments test prices, without assuming p suffices
for any specific graph.
