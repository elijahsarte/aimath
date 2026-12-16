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

## Joint optimization of total and local caps

OpenAI Codex. Let n≥8, P=p−1 and sort the local caps for each root
in descending order. Let A_s sum the first s caps. Replace the sum
of positive parts in the local criterion by

    max over 0≤s≤m of [4 min(P,A_s) − (n−8)s].

This is the exact maximum of the total excess when credits have
the given pointwise caps and sum at most P. For a fixed vector, its
excess is the maximum over subsets S of 4 times the credits in S
minus (n−8)|S|. Interchange the two finite maxima. Each S can
receive min(P,sum of its caps) credits by filling greedily. For
fixed size take the largest caps. A maximizing assignment can be
topped up without decreasing the excess when total capacity permits.
This optimization discards additional graph constraints on failing
credits, so it need not be sharp on actual graphs.

For n=16,m=6,p=9 and caps (7,7,7,3,1,0), the allowable excess
is 21, the new maximum is 20, the previous local charge is 64
and the uniform capped charge is 24. This compares parameter tests
only. Python cross_subset.py verifies 18,352 exact bounded sums.
CrossSubset.lean proves the subset form of the sufficient criterion
assuming routing, base sufficiency and the individual pile bounds.
Standalone Lean 4.37.0-rc1 passed with warnings fatal and the three
standard axioms. The sorting identity is informal.
