# Prism bound with individual three-path packings

OpenAI Codex. Informal theorem under the earlier prism reductions.
Let n pebbles suffice at every target of an n-vertex simple graph.
Fix a vertex r of eccentricity at most three. At every far site
with a single gateway require three internally disjoint paths
to r of length at most four, one a shortest path. Then 2n
pebbles suffice at either target above r in the prism. The
paths can be chosen independently at every site. In particular
no exit assignment shared among sites is required.

Here far sites, gateways and exits have distances three, two
and one from r respectively. Truncate paths at the first exit
and append its edge to r. The two nondirect paths from each
single-gateway site now go through distinct far relays and
distinct other gateways, to distinct other exits. For all roots
satisfying the assumptions this gives prism pebbling number
2n, by the usual lower bound from singles away from one vertex.
The conclusion concerns a prism with hypotheses on the base,
leaving the unrestricted product inequality open.

## Remaining five-hole test

Use prism_local.md and prism_selected.md outside h=4,5. The
four-hole case is prism_mixed_relays.md with its dependencies.
At h=5 exclude a delivery costing seven or less, and two
deliveries, in D. If there is no original singleton use
two_gateway_prism.md. By prism_three_exits.md and the two
lemmas prism_double_live.md and prism_double_vacant.md the
direct gateway of every original singleton can be assumed
to have just one exit. The use of prism_three_exits.md here
is its branch with a wide singleton present. The case with
no such singleton need not assume simultaneous choices.

At an occupied gateway directly offered by a donor fix any
one exit when counting slots. No token is at an exit. A
near token or a far donor with two occupied gateways assigned
one exit isolates that exit. Other direct offers there would
give price at most six. Each nonisolated exit admits at most
two tokens and has a designated gateway whenever offered.
A singleton's horizontal route through an occupied relay and
occupied gateway must use the designated gateway at such an
exit. Otherwise a direct token and the horizontal offer solve
for seven. The direct token is different because the singleton
has only one direct exit and its three paths end at different
exits. Such a route to an isolated exit also solves by the
claimant's choice of a different gateway.

### Four empty exits

Any singleton's packing uses three nonisolated exits, since
all relays and gateways are occupied. So at most one exit
can be isolated. With an isolation the five other donors
fill at least five slots in the remaining three columns.
All three are designated and all packed alternatives to them
use the designated gateways. Thus the fixed choices already
work, including the triangle predecessor correction of
five_audit.md. With no isolation and all four exits directly
offered the same holds. If just three are directly offered,
all six tokens are singletons since the six slots are full.
Their directly offered gateways are single-exit. Every
horizontal offer to the missing column can be assigned that
exit, as no such gateway is designated and the other offers
already use designated gateways. Thus five_missing.md applies.
Two or fewer active columns cannot fit the six tokens.

### At most two empty exits

At one empty exit the non-exit holes in five_low.md need
two vacancies for the routes of any singleton to occupied
exits. There must be a gateway Z seeing no occupied exit,
since four tokens cannot fit into three vacancies leading
to occupied exits. None of the two routes to occupied exits
uses Z. The rest of the argument there forces all six tokens
to see only Z and the other holes to be gateways to occupied
exits. Each packing uses both these gateways, so assign
distinct occupied exits from one packing for every donor.
With no empty exit the count alone suffices.

At two empty exits each of the at least two tokens without
a live or near offer sees only vacant gateways. If each vacant
gateway has an occupied exit, both non-exit holes must be
gateways with one direct token each. The other four donors
are then singletons by slot saturation. Their required packed
routes to occupied exits combine with either direct token
there for six. Thus a vacancy Z sees only empty exits. The
other hole Y is needed by every singleton for its route to
an occupied exit. With Y far there are two Z-only donors
giving price six through Y. Otherwise Y is a gateway to an
occupied exit. At most one token sees it, leaving at least
one Z-only donor. Hence Z has just one exit a. Assign Y an
occupied exit c, since every singleton must use it for that
purpose. No direct token sees Y by price six. As in
five_two_empty.md the Z-only offers exclude live or near
offers at a. Thus the remaining horizontal offers of Z-only
donors to b can all take b, and any live singleton's packed
a offer can take a. For clarity, if the latter uses a
gateway used also by a b offer, its a path is unnecessary.
With two live donors the proof just sends three Z-only
donors through the common Y relay and the fourth to the
designated b gateway. With one live donor the proof in
five_two_live.md needs only its direct b edge. With none
there is no such conflict. This covers the two-exit cases
using the same lifts as in five_two_six.md.

### Three empty exits and a far vacancy

Apply five_separator.md. Slot saturation forces all six
tokens to be singletons. Its flow and cuts use only the
alternative routes with occupied relay, which go to the
designated gateways. For the other routes through the far
vacancy z only adjacency to z is needed. The first-exit
and separator tests still use arbitrary edges of the base.

### Three empty exits and a vacant gateway Z

If Z sees an occupied exit, allow every use of it to end
at one such exit. With no direct token there, five_spare.md
uses only the distinct gateway identities of the packed
alternatives. In its flows a pair at Z exploits its occupied
exit, regardless of the originally proposed destination.
With one direct token there no other donor has a packed
alternative to Z. The slot and isolation arguments force all
ordinary columns to be designated, and all occupied packed
routes use them, as needed in five_spare_one.py.

If Z has at least two exits, all empty, it has no Z-only
donor by our reductions. Thus every column has two direct
tokens, all far. Each token has one live gateway and possibly
Z. Two tokens seeing Z would deliver by matching the output
at Z with an ordinary token outside that pair at one of Z's
two exits. At least one donor in those two disjoint doubled
columns lies outside the pair. Hence there is at most one
mixed token. Name two of Z's exits a,b. Every singleton
offers two distinct other gateways among A,B,C,Z by price
seven. The remaining issue is that singleton packings may
disagree on Z's exit.

Run python3 -B prism_double_hub.py. As in five_network.md
keep six sources and a relay per horizontal offer. A mixed
token needs no relay labels, just its ordinary edge and Z.
Enumerate the two-element sets of other gateways at every
singleton, sorting within identical direct types and treating
the mixed gateway as A or C up to exchanging a,b. In each
quotient allow a unit transit via a nontarget ordinary gateway
but none through Z. The following receipts give two deliveries.

* Three each at two different ordinary gateways.
* Three at one ordinary gateway, one at a different ordinary
  gateway A or B, and two at Z. Use Z at the singly supplied
  gateway's exit.

All six path injections use distinct token pairs, separate
from transit spares. In the integral flow only occupied far
sites whose transit arcs are used can create a new conflict
by identification. Branch on merges of these sites, refusing
to merge different source types, a source with a relay using
a gateway it lacks, or two members of one packed triple of
source and relays. Other merges preserve the routing after
loop deletion. The six fixed injection arcs distinguish even
tokens at coincident sources. The test passed 216 profiles
without a mixed token and 108 with each of the two possible
mixed types, in 2118 quotient states.

## The single-exit vacant gateway

Let Z lead only to c. When there are zero or one Z-only
tokens the five or six ordinary offers force all three
columns designated except possibly for a claim. In the
claim case it is at c, leaving the Z-only donor and four
ordinary singletons at a,b by five_claim.md. Their routes
to c necessarily use Z. Otherwise all horizontal offers use
the designated gateways or Z, so five_audit.md applies.

With at least two Z-only donors no live or near offer at c
is possible. All Z-only donors have a,b horizontal offers,
excluding near and double claims there. For each of a,b
that is directly accessible, every Z-only packing uses its
designated gateway. In particular no occupied gateway can
be offered directly to both a and b, since the Z-only
packing uses distinct gateways. If both exits are directly
accessible, all packed routes to a,b use these gateways.
Assign any other gateways needed on c routes to c. Thus the
corresponding proofs in five_audit.md apply.

If only a is directly accessible there are at least four
Z-only donors. The direct live gateway is A. A horizontal
offer to b uses neither A nor Z. With five Z-only donors
the sixth token needs only its direct a offer in
five_concentrate.md. The b routes can use any gateways.
With four Z-only donors and two mixed tokens use four_dual.md.
Thus a possible conflict between an occupied b and c gateway
is relevant only in four_same.md, four_fixed.md and
four_last.md, when a live singleton uses a horizontal c offer.

In four_same.md, an offer to c through an occupied gateway
already supplies one of the two c arrivals in D, the other
coming via Z. The proof with two different live c routes
through Z and its exceptional common-relay case only needs
the b gateways. The vertical tests at a,b use no c gateway.
In four_fixed.md when X is empty in T the extra donor
replacement uses A only. When X is occupied in T the clean
path exclusion uses a,b offers or the reverse path to Z
via A. No packed c offer of a live singleton is needed.
In four_last.md either such a c offer through an occupied
gateway gives the immediate solution or both use Z. The
remaining uses of occupied gateways are for a,b only. This
also covers the spread correction in occupied_source.md
where the two protected routes are toward a and b.

Finally with all six Z-only use six_vacant.md. When a
donor stands over a T spare, apply occupied_source.md to
that donor's two routes, which have distinct gateways.
All tokens are then concentrated, so one packing suffices.
Otherwise the base experiment needs common gateways only
one exit at a time, chosen after the first exit appears.
There is no need to use one choice at both a and b.

All statements here concern informal graph reasoning and
finite Python computations, with no Lean promotion.
