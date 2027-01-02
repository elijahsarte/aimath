# Exact ceiling capacity of rooted forests

OpenAI Codex. Attach each tree of a nonempty forest to a common
external root by one edge from its top vertex. Let y be the number
of pebbles delivered there by pairing toward the root bottom up.
For a stock C on forest vertices put W=Σ ceil(C(v)/2).

For each vertex write h(v) for the height of its descendant subtree.
A leaf has height zero. Define

    B = Σ_v 2^max(h(v)−1,0),    L = 2^max_v h(v).

**At every prescribed output y≥0, the maximum W is exactly B+Ly.**

A leaf allows 2y+1 pebbles, with weight y+1. Combining forests adds
their intercepts and takes the larger slope, since all output can be
assigned to a maximizing side. Placing a new vertex above a forest of
slope L gives intercept B+L and slope 2L. Indeed if that vertex starts
with x pebbles and receives z, then ceil(x/2)+z≤1+2y. Its own weight
plus the children's is at most B+L(1+2y) since L≥1. Equality is attained
by x=0 and z=1+2y. This also proves the stated height formulas.

ForestCapacity.lean proves both directions in the recursive forest
model at every output. The identification with graph routing uses
the informal inward-move argument in tree_prices.md. In particular
the maximum weight failing at an empty root is B.

## Spanning trees for prisms

Suppose p suffices on G and choose a spanning tree rooted at r with
n vertices, height d≥1. Compute B on the forest obtained by deleting r.
Then the following conditions suffice for solvability in the prism at
(r,false) from 2p pebbles:

    p ≥ B,     p+2 ≥ 2^d+n−d.

Apply prism_minimal_test. The test configuration has weight p+1, so
if the root is empty the tree routes one pebble inward. At support s,
the tree price bound gives m+s≤2^d+n−d≤p+2. This is exactly the
required price since test mass is 2(p+1)−s. An occupied root needs
one pebble, affordable since p≥n. Only the first delivery requires
the tree. Remaining supply can use all edges of G.

For d=3, B=n−1+k where k counts depth-one vertices with grandchildren.
It suffices that p≥n+max(3,k−1). Thus one can search for a breadth-first
tree routing every distance-three vertex through a small common set of
first neighbors. This is an informal consequence of the formal recurrence,
the packet price argument and the formal prism test. No claim is made
that these conditions are necessary for graph solvability.
