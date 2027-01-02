# Unequal bipartite crown partners

Let I have m ≥ 5 elements and J have n ≥ 0. Start with the complete
bipartite graph with sides m and m+n. Delete m matching edges indexed
by I, one per short-side vertex. The J extra long-side vertices remain
adjacent to every short-side vertex. CrownPlusPartner proves that the
result has pebbling number 2m+n and preserves ordinary and odd bounds
on taking a product. In particular it satisfies Graham's inequality
with any base having the odd condition at its pebbling number. Adding
back arbitrary edges preserves the result by OddPartner.map and the
order lower bound. For n=0, CrownPartner covers m=4 as well.

At an original target, choose two distinct indices i,j different from
the target index. Remove long i, short j and the extra vertices.
The core contains a spanning crown on m−1 indices, via swapping i,j
on one side. Each removed vertex has a core neighbor and every removed
vertex not adjacent to the target has a two-step path via another
removed vertex. Thus OddPartner.extend_order applies. At an extra
target every nonneighbor has two common neighbors with it.

Standalone pinned Lean checks passed with warnings fatal and only
standard axioms. The general partner problem remains open. At m=4
the same reduction would retain the six-cycle, whose order is below
the eight needed to pay distance three from a single pile.
