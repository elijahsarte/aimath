# Alternating paths give a full even permutation action

OpenAI Codex. Informal consequence of star_budget.md for r≥2.
Keep the minimum-square balanced partial coloring. Freeze the h
exceptional labels used at both u and v, and call the remaining
j−h exceptional labels mobile. There is at least one mobile label
by the deficit calculation in absorb_star.md. Write X for the
U+j−h crossings at u excluding the frozen labels, Y for the V
ordinary crossings at v. Positions mean edges, even when two
edges have the same interior endpoint.

For every mobile label E, **the two interior holes other than its
crossing to u avoid every interior endpoint of X and Y**. Moreover,
using the two path operations below, every even permutation of the
labels on X and Y which places mobile labels in X is attainable.
The frozen matchings never change. All other crossings remain fixed,
and each mobile label keeps its same two other holes throughout
the completed operations.

Indeed choose E at e in X, an ordinary at g in X and an ordinary
at f in Y. First exchange E with the ordinary at f. The first
forced endpoint rule moves E to f and the ordinary to e. Then
exchange E with the ordinary at g. The second rule moves E to g
and that ordinary to f. This cycles the labels at (e,g,f), restoring
both port counts and hence minimum square sum. All alternating paths
here change exactly the paired interior holes, also when they coincide.
The two other E holes cannot be the hole of the ordinary used in
either exchange, since a common hole would have been the forced
length-zero path. This excludes Y and the ordinary positions of X.
Any other mobile label can vacate its position by such a cycle,
without touching E. This proves the endpoint exclusion for all of X.

To realize prescribed mobile locations, first correct the set of
positions occupied by mobile labels, exchanging a wrongly occupied
position with an ordinary vacancy in X via any f. Two mobile labels
can then exchange their positions using three such moves through a
spare ordinary position in X. It remains to permute the ordinary
labels by an even permutation. Move a mobile label from e to a given
ordinary position g via f, then back to e via a different position
f′ in Y. This realizes a three-cycle on g,f,f′. Both orientations
are available by repetition. These cycles generate the alternating
group on the ordinary positions. Start with one g and two positions
of Y. Enlarge one point at a time using a cycle meeting the current
set in two points. Conjugation by its alternating group moves that
pair to any unordered pair, and inversion gives both orientations.
This proves the claim, including the initial three-point case.

In particular at least U+j−h=k−V−h distinct interior vertices
are forbidden for all the extra holes simultaneously. This limits
where the other leaf crossings may occur. It does not by itself
contradict minimality. The Python replay port_orbit.py checks the
abstract permutation action for six small parameter triples, without
assuming those triples come from actual critical graphs.
