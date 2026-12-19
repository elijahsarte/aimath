# No packing needed through a gateway with four exits

OpenAI Codex. Informal strengthening of prism_double_hub.md.
Let n pebbles suffice for all targets on an n-vertex simple graph
and let r have eccentricity at most three. Require three internally
disjoint paths to r of length at most four, including one shortest,
only from a far site with a unique gateway having **at most three**
exits. Then 2n suffice in the prism at either target over r.

Use the earlier theorem at the level of its odd test D. Its
proof for h≥6 requires paths only for unique shortest routes.
The tests at h≤2 use none. At h=3,4,5 it needs packings only
for original single-gateway far donors (singletons), except
possibly for the extra unit of four_last_singletons.md at h=4
with three empty exits. There, an extra unit at a singleton
whose gateway has four exits creates a pair with its spare.
A shortest route via an occupied exit solves in the reverse
compression with at least n left. Thus we need only consider an
original singleton P through a gateway Z with at least four exits.
Here P denotes both the site and its token, an original pair.
Use the price h+2 exclusion, and the price h+3 binary conclusion
of prism_local.md and its predecessors.

Let b count empty exits. If all exits of Z are empty, then h=5,
b=4 and all gateways are occupied. Only two tokens can see Z by
price seven, and all others would have to match P directly on
one of these four exits through another gateway or by a near
claim, solving at price six or less. Otherwise Z has an occupied
exit d. So Z itself is vacant, P is its sole direct donor by
price five, and a horizontal offer to Z through an occupied
far relay from any other token solves for six.

With b=0 the at most h−1 vacant gateways cannot hold h+1 direct
offers because no two may share one. In all cases, tokens at exits
are excluded. A near token at a gateway isolates an empty exit
since another direct offer there via an occupied gateway or a
near claim combines for at most five. A path avoiding any one
specified internal site exists by n sufficiency. Indeed a cut
site separating x from r would defeat n pebbles placed as singles
except for holes at the cut and r and an extra pair at x.
We always truncate paths at their first exit.

## Three holes

Only one exit a is empty. The other three tokens must be far
since a near claim would leave no direct offer for the others.
They each see at least two occupied gateways, all leading only
to a. A singleton with a packing would have an unblocked path.
Another unpacked singleton cannot see an occupied gateway.
Two different gateways deliver for six, so T is binary with five
holes, including r,a. At least one of P,Z,d is a T hole by
transferring P vertically.

If the three sets of gateways together use at least three sites,
Hall gives distinct representatives, one per token. Each is a T
hole. Otherwise send the corresponding pair to its representative
and transfer vertically there, then use its T spare to reach a.
The other two representatives provide a pair at a in D for the
second T arrival. This exceeds the hole budget. Thus the same two
gateways A,B work everywhere. If any of the three donor sites is
occupied in T, both A,B are T holes by transferring at that donor
site instead. Otherwise a donor site x is a T hole. In particular
at least one of P,Z is a T hole, since if both were occupied all
of Z's at least three occupied D exits would have to be T holes.

Choose x among the three donors, taking a T hole if present.
Outside r,a,A,B,Z,P,x at most one T hole u remains. Use the
width_five.md bypass from x marking a,A,B,Z and also u if
present. A sole Z allows P to join the path there and send via d.
A path missing a,A,B,Z already reaches an occupied exit directly
in D. In either case the other two donors use A,B for another
delivery. For a sole A or B the path to the occupied exit avoids
u and that exit has a T spare. Transfer there. For a sole a,
its predecessor is a gateway outside the marks and has a T
spare. Transfer there and combine with the vertical arrival at a
from the other two donors via A,B. These spares are separate
even when pair sources coincide.

## Four holes and two empty exits

At h=4 no other singleton with a packing is possible. Each of its
three paths must hit one of the three nonroot holes, so the one
through Z would hit no other hole and would combine with P.
When a,b are empty exits Z is the only remaining hole. Thus all
other far donors have at least two occupied gateways. Fix one exit
per such gateway. A near or doubled claim at one exit isolates it
by price six, leaving three tokens restricted to the other exit.
There too each would be a near or doubled claim. Hence all four
see the same two distinct gateways A,B to a,b respectively.

If one of these four donors can reach Z before any exit, start
at the last A or B on such a path using one direct pair and
the gateway spare, or just use the path if neither occurs.
Combine with P at Z and retain the opposite gateway for three
other tokens to deliver again. Otherwise a path from P avoiding
Z cannot hit A or B before its first exit, by reversing the
prefix to P and appending the edge to Z. Use this path. At an
empty exit supplement it with one direct offer. In every case
three tokens through the unused gateway complete the solution.

## One empty exit at four or five holes

Write a for that exit. At h=4 if the remaining nonexit hole Y
is far or a gateway with an occupied exit, at least three tokens
besides P must use only occupied gateways. As above none can be
a singleton. Thus these would all be isolating claims at a.
So Y is a gateway leading only to a. Every other token must be
far with direct offers to Y and a common occupied gateway A.
Indeed no singleton can see Y alone, any two different occupied
gateways at different donors solve for six, and a near claim
would exclude all other occupied offers.

At h=5 at least four tokens see only vacant gateways, since three
live or near offers to a solve for seven. At least one vacancy
leads only to a by pigeonhole. No packed singleton can occur.
It needs two paths to occupied exits, each hitting a nonexit
hole. Neither can use the vacancy leading only to a. If one
uses Z alone among these holes it combines with P for six, so
both would need the single remaining hole. Every donor seeing
only vacant gateways leading only to a therefore needs at least
two such gateways. Such a donor exists since at most three can
see a vacancy with an occupied exit. Thus the other two holes
are gateways A,Y leading only to a. At least three donors see
both and no other gateway. Two of them through A match any near
or live offer at a for seven. Hence all five donors besides P
see A,Y.

### A common path argument

There are k=4 or 5 ordinary tokens. Starting a suffix from A costs
p=1 or 2 such tokens respectively, starting from Y costs two.
Both gateways together can always deliver via a. A path from an
ordinary donor to an occupied exit or Z avoiding A,Y and all
exits internally would solve. In the latter case use P directly
to Z. The remaining k−1 tokens can deliver using the gateways
since p+2=k−1. Call such paths excluded.

Suppose a suffix exists from A or Y to an occupied exit with
interior avoiding A,Y,Z and all exits. Use also a path from P
avoiding Z, stopped at A,Y or the first exit, whichever comes
first. If the paths meet before these stops, splice for a delivery
from P to the occupied exit, leaving all ordinary tokens. The
same works if P reaches an occupied exit directly. If P reaches
a, use p+2 ordinary tokens to start the suffix and send one via
the other gateway to a. Finally, if P reaches A or Y, we have
k+1 inputs to the two gateways with one input prescribed.
Start the suffix at its gateway and send twice at the other.
This costs at most k+1 inputs since two outputs require just
two further inputs beyond the cost of one. Either gateway can
accept the prescribed input. Only the gateway endpoint can be
shared between prefix and suffix in this construction.

Otherwise take a path from an ordinary donor avoiding a to its
first exit. It must pass Z since neither an excluded path nor
such a suffix exists. Before Z it must hit A or Y. Keep the
segment from the last such gateway to Z. Start it with at most
two ordinary tokens and supplement at Z with P. To finish, two
other ordinary tokens can reach a along paths avoiding A,Y,Z
and all exits internally, with disjoint internal transit spares.
Indeed allow a unit injection from each of those two tokens,
and unit transit through each occupied nonexit other than A,Y.
A cut of capacity one either removes one injection or removes one
transit site. In either case use a width_five.md bypass from a
remaining token marking A,Y,Z,a and the removed transit site,
omitting the starting site. Such a bypass must reach a alone,
since any other ending would give an excluded path or suffix.
Hence integral flow gives the two paths. Neither can touch the
kept segment internally, since it could then follow that segment
to Z, an excluded path. Initial injections never use transit
spares at their starting sites.

## Five holes and two empty exits

At least two tokens see only vacancies, so the other hole Y
is a gateway. If Y leads only to empty exits, a Y-only donor
would require a packing to an occupied exit avoiding Z, which
cannot exist. If Y has an occupied exit, the second token at a
vacancy is its sole direct donor. The other four must fill all
slots at the two empty exits. They have no near or doubled claim
as this would isolate a slot, and no token can use both exits
by saturation. Thus all four are singletons with packings.
Their routes to occupied exits must combine with one of the
direct offers at Y,Z for six.

## Five holes and three empty exits

Use the incidence argument of prism_broad.md for the five ordinary
tokens. None can be an unpacked singleton as Z is the only
vacancy. Thus their profile is A,A,B,B,C or A,A,B,C,BC with
distinct designated gateways to a,b,c. Each ordinary singleton
offers each other designated gateway horizontally. No packing
is needed from P for these conclusions.

Use five_triangle.md and the mixed paragraph of five_isolated.md
with the reserved arm replaced by P,Z,d. The price-eight and
vertical arguments force T holes at r,a,b,c and at least one of
P,Z,d. This last hole cannot be a horizontal relay to an ordinary
gateway since P sees only Z. All direct sources in the mixed
mask are ordinary, so B,C are forced T holes and the vertical
transfer from the B singleton toward A works unchanged. In the
plain mask the two residual holes are the doubled sources, as
in five_triangle.md. This gives the same triangle of ordinary
sources. Use the following details to account for the vacancy.

No path from the triangle to its first exit can visit Z. Otherwise
stop there and take the suffix from the last marked source or
ordinary gateway before Z. One ordinary pair feeds this suffix,
and P supplies the second at Z. After sending via d, a different
doubled gateway has its spare and both direct tokens, and a third
token can relay through its source spare. The last-mark rule
keeps that spare available. Thus the resulting two deliveries are
impossible under failure. This also excludes P before any exit.
Paths to occupied exits and to a,b,c now obey the clean-path
conclusion of five_triangle.md with the predecessor correction
in five_audit.md. The spare restored at Z in its three-pair base
test cannot be used because Z is unreachable from the triangle
before the first exit. This gives the same three independent
arrivals at C and the vertical contradiction.

## Strictness and verification

Take six exits, six gateways including G, six far bridge sites,
six far sites in a set S, a far vertex x and the root. Make the
four sets of six cliques. Join consecutive cliques completely
in the order exits, gateways, bridges, S. Join r to all exits,
x to S and G, and G to S. There are no other edges. G sees
everyone except itself and r. Hence four initial pairs suffice
as in prism_local.md. With at most three pairs at order mass
there are at most six holes including the target. Any five
other deletions leave the graph connected, so an initial pair
can reach the target through occupied interiors. All singletons
see G with six exits, but x cannot avoid G in four steps to r.

Run python3 -B prism_four_free.py for the exact finite incidence,
path budget and example checks. This does not formally verify
the graph argument or its earlier dependencies.

## Audit scope

At three holes if both P and Z have T spares then all three
or more occupied exits of Z are T holes. The three positions
beyond r,a would already be spent. This contradicts the need
for either A,B or at least one ordinary donor site to be empty.
To test the representative count it suffices to keep two
offers per ordinary token, retaining at least three sites in
their union if present. Indeed begin with any two per token.
If their union has size two, replace one offer by a third
site on a token having it. Relabel the resulting union into
six positions. The exact test checked 665 triples admitting
distinct representatives and 15 common pairs, 19 retained
hole budgets and eight prescribed-input allocations. The
one-exit tests use two occupied labels at four holes. Two
different offers at distinct donors are already excluded by
price six, so a third such label is unnecessary.

The example has 187 edges. Removing G raises the maximum
distance from r to five, and also removing x lowers it to
four, proving the required distance obstruction. Each of
the 65780 five-site deletions leaves a connected graph.
The conclusion for fewer deletions follows since any two
surviving sites can be kept when enlarging the deletion.

PrismFree.lean checks the binary stock arithmetic, both
gateway budgets and the cut lower bound given a path per
token and bypasses of every single transit site. This is
a statement on lists with two distinct injection labels.
Neither bypass existence nor the graph theorem is formalized.
