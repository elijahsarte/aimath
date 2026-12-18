# Edge products from the second adjacency walk

OpenAI Codex. Under the hypotheses of slot_walk.md let y=Zᵀd,
h=Ad, and D=uᵀd. Every value of h and D is known from the saved
neighbor lists. The opposite graph satisfies the identity

    Σ_{jk in E(B)} yⱼ yₖ = 12 dᵀh + 2 hᵀh − 60 Σ hᵢ − 60 D + 2 D².

Indeed multiply By=Zᵀh+D1−60v by yᵀ and divide by two. Use
ZZᵀ=24I−J+4A, dᵀ1=60, Z1=4u−1, Zv=d+u and Σ hᵢ=dᵀd.
The left sum is over unordered edges. Fix the exceptional and
exceptional-to-ordinary adjacencies and subtract their terms.
All remaining vertex weights are known, since y at an ordinary
vertex involves only its degree and its exceptional neighbors.

The remaining edge sets are either a single simple graph or
two simple graphs and a bipartite graph according to the signed
partition from isolated_corner.md. For each graph collect the
attainable products, grouping vertices by weight and residual
degree. Delete a specified vertex. Choose a count from each
remaining class summing to its residual degree. Subtract one
from each selected neighbor degree, merge identical classes,
and add the contribution from the removed edges to every total
from the smaller state. This is exact because every permutation
within a current class preserves the residual constraints and
cost. For bipartite graphs choose neighbors only in the opposite
part. A simple graph with constant weight, or a bipartite graph
constant on one side, has its product determined by the degrees
alone once graphicality is known. The edge sets of different
parts are independent so their possible totals add.

Run python3 -B slot_product_audit.py for direct enumeration
through order five with signed splits, checks outside the
attainable set and verification of the target inputs.

Run python3 -B stub_exact.py 14 --product to require this test on
the same states that witness the energy and exceptional walk sums.
For each ordinary mask class keep the list of individual y values
aligned with the two residual degree lists. The contribution from
exceptional-to-ordinary edges is precisely the dot product of the
five exceptional weights and the five ordinary-neighbor sums in
slot_walk.py. Deduct this once, alongside the induced exceptional
product. Check the balance against the three residual graphs (or
one if unsplit). Run python3 -B slot_coupled_audit.py to compare
this coupling with direct labeled attachment and graph enumeration
on 400 small instances including both modes and negative controls.
