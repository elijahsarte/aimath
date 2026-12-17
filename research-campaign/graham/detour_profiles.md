# Short detours after deleting holes

OpenAI Codex. Informal extension of disjoint_prices.md. Let the base
root have eccentricity three, let p=n+g be sufficient, and take
0≤g≤2. Assume K≤g+1 in the adaptive capacity theorem. For each
1≤k≤4−g, assume that deleting any k nonroot sites leaves every
remaining site within distance k+2+g of the root.

Then 2p suffices at this prism root. As before test D with ceiling
weight p+1. Its mass is p+g+h+2 where h counts empty sites. An
occupied root suffices, so assume the root empty. An inward solution
exists by the K bound and gives a packet of cost at most eight.
If h+g≥6 this suffices.

Otherwise, if h≥2, delete all h−1 nonroot holes. A pair exists
since the total exceeds n. A path from a pair to the root costs its
length plus one using one pebble at each intermediate vertex. This
is at most h+g+2. If h=1 and g≥1 take a shortest path at cost at
most four. Each of these cases leaves p for another delivery.

Finally h=1 and g=0 leaves exactly two pairs after reserving one
pebble per nonroot site. If one is at distance at most two its
delivery costs at most three. Otherwise use a shortest path from
one pair. The other pair cannot start at an internal site of that
path. Delete those two internal sites and use a detour for the
second pair. The two deliveries use disjoint resources even when
the pairs start at the same site.

For examples let A and B be cliques of size q. Join the root to all
of A and a far site to all of B. Add just two disjoint matching edges
between A and B, and q−2 independent relay vertices each adjacent to
all of A and B. K=0 since the far site has the two direct shortest
paths and every unmatched B vertex can use any relay and any A site.
The far site has only two shortest paths. For q=5 at gap zero and q=4
at gap one the previous disjoint-shortest-path criterion does not
apply. The Python deletion tests verify the new geometric hypotheses.
They do not assert p suffices on these graphs.
