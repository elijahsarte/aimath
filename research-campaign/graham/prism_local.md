# Six sites suffice for choosing exits

OpenAI Codex. Informal extension of prism_selected.md with
the same dependencies. Let n pebbles suffice on a simple graph of
order n and let r have eccentricity at most three. Keep the notation
of exits, gateways and far sites. Suppose that for **any set of at
most six single-gateway far sites** one can select one incident exit
per gateway so that each of those sites has the packed paths of
prism_selected.md. The selection may vary with the set. Then 2n
pebbles suffice at either prism target over r.

## Where to make the choice

Use the opposite configuration D and its h+1 pairs as there.
At h≤2 no selection is needed. At h=3 a single-gateway pair
source may use its own three paths. At h=5 choose the selection
only for the single-gateway sites hosting original pairs. There
are at most six. At h=4 include also the site of the extra unit
in the reverse compression if it exceeds D by exactly one unit
and that site is single-gateway and far. This is determined
before choosing the packing. Again there are at most six sites.

The four- and five-hole proofs four_audit.md and five_audit.md
now apply verbatim. The horizontal transfers are requested of
original pair tokens, including tokens at relay sites, and in
four_last_singletons.md also of the new token at that extra unit.
At price seven for four holes, or eight for five holes, no extra
unit is possible. If the four-hole price-eight test finds more
than one extra unit the reverse compression already supplies the
second delivery. Transit spares, tokens from arbitrary base
experiments, and paths supplied by n sufficiency have no packing
requirement. The conclusion at these two hole counts therefore
uses just the selection for the indicated sites.

## Reverting to all shortest edges

At h≥6 use the adaptive proofs on the original graph with **all**
gateway-to-exit edges available. These need two alternatives
only at sites with a unique shortest route. Such a site has
one gateway with just one exit. Applying the assumption to the
site alone gives the two required alternatives via distinct far
neighbors and distinct other gateways, ending at distinct other
exits. Each site can keep its own paths. The adaptive arguments
already allow multi-exit gateways and freeze their receipts
before testing the single-exit branches. In particular shared
gateways of alternative paths from different sources need no
common selection. For the branch growth count one may keep
the indicated distinct gateways and redirect a multi-exit
gateway as in branch_growth.md.

Use growth_sum.md and nine_holes.md for h≥9 and two_at_eight.md
and two_at_seven.md next. At six holes use six_shared.md and
six_dense.md in their original multi-exit setting. In the last
case L=2,k=0 a return to the own exit is impossible with our
choice of alternatives. The multi-exit argument six_bypass.md
also covers that case. For L=2,k=1 use six_target.md, six_cut.md
and six_ordinary.md with the first-pair trace in prism_selected.md.
These are exactly the earlier hypotheses on alternative paths,
which are per donor. No n sufficiency of a pruned graph is used.

## Strictness on an n-sufficient graph

Take seven exits and eight gateways G,A₀,…,A₆, with all edges
between these layers and all edges within each. Join r to the
exits only. Take seven far sites Yᵢ, adjacent to G and Aᵢ, and
21 further far sites Xᵢⱼ, one per unordered pair of distinct
indices. Join each Xᵢⱼ to G,Yᵢ,Yⱼ. Make the X sites a clique
and the Y sites a clique, with no further edges. The X sites
are precisely the single-gateway far sites.

At Xᵢⱼ the direct gateway must be G. The other two paths are
forced through Yᵢ,Aᵢ and Yⱼ,Aⱼ since no adjacent X offers
another gateway. Thus the selected exits of G,Aᵢ,Aⱼ must
all differ. Globally this would require eight distinct exits.
For any six X sites the index graph has at most six edges and
is 3-degenerate, since minimum degree four would require at
least five vertices and ten edges in a subgraph. Greedily use
four of the six exits different from the one at G. In fact this
works for every proper subset of the X sites by giving a missing
pair of indices the same exit and the others distinct ones.

To see that n suffices, note that G sees every other vertex
except r. With four original pairs and target r we may assume
r empty, so bring a unit from each pair to G and send four
pebbles from G to r. For every other target just two units
at G suffice. If a of those four pairs start at r, send them
to one exit for floor(a/2) units at G. The other 4−a pairs
add at least a unit each, keeping both pebbles of any pair
already at G. The total is at least two.

With at most three pairs and n pebbles there are at most six
holes, one the target if empty. Removing at most five other
vertices leaves the graph connected. The exits and gateways
remain connected to r when present, and both far cliques
remain nonempty. Some Yᵢ,Aᵢ pair survives, as does some edge
from an X to a Y by six disjoint such edges. These connect the
cliques to the rest. Hence a pair, which must exist if the
target is empty, can reach it along a path with occupied
interior. This verifies all targets.

Run python3 -B prism_local.py. It checks all 420 packed
triples on the 21 maximal proper subsets, the forced gateway
choices, two systems of seven independent links, and five
pair allocations. The universal graph arguments remain informal.
