# Sharp price of a solvable rooted tree configuration

OpenAI Codex. Informal argument. Let a rooted tree have n vertices and
height d≥1. In a solvable configuration with empty root let s count
occupied vertices and H=n−s. Write m for the least number of initial
pebbles in a solvable subconfiguration. Put k=max(0,d−H). Then

    m ≤ 2^d − (2^(k+1)−k−2).

The bound is best possible for every n,d,s with 1≤d,s<n. The same
upper bound applies to any graph admitting a solution using only moves
strictly decreasing the distance to the root, with d its eccentricity.

## Dependency path proof

For trees one can restrict to inward moves. Count the moves across
each edge in a solution, cancel opposite pairs and delete the remaining
outward edges together with everything in their descendant branches.
Cancellation increases the final balance at both ends. For deletion
only the root component matters, and the deleted outgoing edges had
consumed supply there. The remaining counts are feasible in order of
decreasing depth. In particular this works for a minimum packet.

Take a minimum inward packet and trace one root arrival back to its
initial pebbles. Each move joins two parent pebbles, so the resulting
binary tree has m leaves. If h is the largest leaf depth, the leaf
weights 2^(h−depth) sum to 2^h. Take a deepest branch. Its vertices
give a simple path in the graph. Every occupied intermediate vertex
must supply a leaf at that depth. Otherwise an unused initial pebble
there replaces the whole subtree producing that intermediate pebble,
strictly reducing the cost. The same reasoning applies directly to a
minimum inward packet on a general graph.

If a of the intermediate sites are occupied, h≤H+a since the root
is empty. Their distinct contributions to 2^h−m are at least
Σ_{i=1}^a (2^i−1)=2^(a+1)−a−2. The resulting bound at h is
nondecreasing up to d. Indeed for h≥H one step gains 2^h and loses
2^(h−H+1)−1, with H≥1. This gives the claim.

For equality take a d-edge path from the root and n−d−1 extra leaves
at the root. Put one pebble on each of the k deepest internal path
vertices and 2^d−2^(k+1)+2 on the endpoint. Occupy s−k−1 extra leaves
with one each. These singletons cannot contribute inward. The path
weight is exactly 2^d, so every path pebble is necessary, and pairing
from the endpoint suffices.

## Consequences

Any rooted sufficient threshold p on the tree is at least 2^d+n−d−1.
Indeed put 2^d−1 on a deepest vertex and a singleton at each vertex
off its root path. No off-path branch can contribute. Since the saving
is at least k, the bound yields m+s≤p+1. Thus whenever mass M≥p and
M+s≥2p+1, one can reserve a first packet and retain p for a second.
An occupied root works too since p≥n. More sharply, for an empty root
it suffices that M≥p+2^d−(2^(k+1)−k−2). This support-sensitive criterion
also supplies the opposite layer test in a prism.

TreePrices.lean proves the arithmetic envelope and linear consequence
from the path inequalities. The graph arguments above are informal.
tree_prices.py explores all legal directions in the minimum-price search,
including moves away from the root. Its separate equality tests use
integer path weights.
