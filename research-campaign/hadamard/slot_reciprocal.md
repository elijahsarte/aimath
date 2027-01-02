# Propagating edges required by neighbor sums

OpenAI Codex. Informal refinement of slot_arc_walk.md. For each
candidate sign pattern at site i retain the intersection and union
of all possible neighbor sets realizing the attribute demands.
An edge in the intersection must occur. An edge outside the union
cannot occur. Thus when testing a candidate at k against this
pattern at i, require the product to be three in the former case
and minus one in the latter. Recompute the allowed neighbors and
continue until both sign lists and edge bounds stabilize.

At any full solution the actual neighbors give one set in the
enumeration at each surviving pattern used by the solution.
Induction therefore preserves every solution. Since the sign lists
shrink, required edge sets only grow and possible edge sets only
shrink, the process terminates.

A small example uses four row sites, each allowed a single
positive position among four, with intersection one encoding
adjacency and zero encoding nonadjacency. Every row needs one
neighbor. Columns can take any bits and require zero neighbors.
Give the four rows respective attributes 0,1,2,3. Requiring the
neighbor weights 1,0,0,0 passes local attribute tests. However,
row 0 must choose row 1, so it cannot support the demands of
rows 2 and 3. The reciprocal test rejects. Requiring 1,0,3,2
instead permits two equal first rows and two equal last rows
using another position.

Run python3 -B slot_reciprocal_audit.py for 500 exact consensus
comparisons, 600 enumerated small sign systems and the two
explicit controls. Run python3 -B stub_exact.py 14 --reciprocal
--signed for integration. The rule does not guarantee a
complete graph realization.
