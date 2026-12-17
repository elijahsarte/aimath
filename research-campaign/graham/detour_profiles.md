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

## Exact base and prism numbers for the entire example family

OpenAI Codex. Write X_q for example(2,q−2), with q≥4. Name the two
tip vertices a,b adjacent to A,B respectively. There are no edges
within the relay set. The two matching edges are A₁B₁ and A₂B₂.
The order is 3q. The following argument gives

    π(X_q) = 3q,     π(X_q □ K₂) = 6q.

This is an informal proof with exact finite checks for q=4,5.
The order lower bound in both cases uses one pebble everywhere
except the target. No novelty assertion is intended.

First let q≥6. Deleting fewer than q vertices leaves both cliques
nonempty and every surviving tip and relay attached. Either a relay
survives or at most one further deletion was possible and at least
one matching edge survives. Thus the graph remains connected.

At mass 3q and empty target, let h count empty sites. If h≤q, remove
the other holes. There is a pair, and a path from it through occupied
vertices solves. Otherwise the total excess over one per occupied
site equals h≥7, giving at least four disjoint pairs. No pair need be
considered at a neighbor of the target since that solves immediately.

* For a target in A the four pairs must be in B or at b. Pool four
  pebbles at B₁, reachable by one edge from each such site, retaining
  any local supply. Route by A₁ to the target, stopping early if needed.
* For a target a, two relay pairs can meet at A₁ and solve. Four pairs
  in B or at b suffice via B₁ as before. In the remaining case use two
  on that side to put a pebble at A₁, joining one from a relay.
* For a relay target the pairs are on the two tips and other relays.
  Two pairs can meet in A or two in B, since each pair can choose at
  least one side. This solves. The opposite side cases are symmetric.

This proves the base threshold. The diameter is three. After one
deletion at least one matching edge and a relay remain, so the
diameter is still at most three. In particular K=0 at each root
of eccentricity three. After two through four deletions the diameter
is at most four, using a relay if available and the matching otherwise.
The detour criterion and radius_two_prism now apply to all roots.

For q=4,5 there are four root types up to symmetry, represented by a,
A₁, A₃ and one relay. detour_base.py enumerates nonempty supports
avoiding each target. A pair connected to the target by occupied sites
suffices. All excess therefore lies outside that component, where a
stack of four or eight already solves according to distance. The script
enumerates all remaining excess allocations sorted on interchangeable
vertices, checking the twin condition. Its search permits every legal
move and recurses on strictly smaller mass. The representative counts
after these screens are (3805,38,829,0) and (16386,81,1982,0).
Every search succeeded.

detour_all.py checks all four root types after up to four deletions.
All 1,471 deletion sets per root type pass at q=5. At q=4 only the
four-deletion test has exceptions, respectively 6,3,5,2. Then h=5,
so the odd-pile configurations have mass n+7 and exactly six pairs
beyond the singletons. Any pair in the six-step ball of the punctured
graph gives an occupied packet of cost at most seven. The script tests
every remaining distribution of six pairs, respectively 1331,113,407,2
cases. Each solves in at most six moves. Tracing the ancestry of the
arrival uses at most seven initial pebbles, leaving n for the other
delivery. This completes the finite exceptions.
