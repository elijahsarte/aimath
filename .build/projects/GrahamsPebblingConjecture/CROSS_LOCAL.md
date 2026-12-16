# Local pile thresholds in the partner

Suppose the route of CROSS_FOUR.md holds on G with parameter n.
For each target t of H let L(t,i)+1 pebbles at i suffice to reach t.
For example take L(t,i)=2^dist(t,i)−1 in a connected graph by
successive pairing on a shortest path. Let H have m vertices and
sufficient number p. A new sufficient condition for the product
bound np, for every t, is

    (n−1)m + 4(p−1) + Σᵢ max(0,4L(t,i)+8−n) + 1 ≤ np.

Indeed if the credit vector fails, its total is below p, and no
credit can exceed its own L. The positive part bounds exactly the
worst excess of the route cost over n−1+4k at each site individually.
When all L≤7 and n≥36 the test reduces to

    (n−4)(p−m) ≥ 3(m−1).

For example m=19,p=20,n=58 meets this test, while the uniform capped
test of CROSS_FOUR.md requires n≥71. These are parameter comparisons,
without asserting an exact pebbling number for any example. The new
test does not help at p=m>1. Retain the old test for large distances.

CrossLocal.lean formally proves the local criterion assuming the route
and individual pile thresholds. It also proves that it suffices to
construct the route on configurations of mass at least n containing
no positive solvable stock of mass at most four. This latter statement
uses well-founded removal of cheap stocks. The residual group selection
and counts remain the gap. Both theorems passed pinned standalone Lean
with warnings fatal and only the three standard axioms. cross_local.py
checked 2112 sharp single-site sums by exhaustive credit enumeration
and 17035 additional parameter triples for diameter at most three
against the previous criterion.
