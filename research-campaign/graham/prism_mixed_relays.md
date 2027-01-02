# Independent horizontal paths at four holes

OpenAI Codex. Informal theorem with the dependencies of
four_audit.md. For h=4 individual three-path packings at
single-gateway far sites suffice, including when different
donors' packed alternatives use a gateway with different
exits. In view of prism_broad.md, prism_three_exits.md,
prism_double_live.md and prism_double_vacant.md assume every
original singleton has just one exit on its direct gateway.
If there are no singletons use two_gateway_prism.md as before.

## At most two empty exits

An unblocked path solves for five, so the three packed paths
meet all three nonroot holes exactly once each. With one
empty exit use four_low.md. In its final case each singleton
needs both vacant gateways Y,Z via different far relays.
Choose distinct occupied exits for Y,Z from any one packing.
These work for every singleton. With two empty exits use
four_two.md. In its first case there is just one singleton
and hence one consistent choice. Otherwise no donor sees Y,
and each singleton's occupied-exit path uses Y. Choose any
one occupied exit of Y for all of them.

Each directly offered gateway in this latter case sees just
one empty exit. A direct offer to both a,b would match the
singleton's own offer through a different gateway for six.
The proof of four_two.md only uses the other horizontal
offers toward one empty exit at a time, grouping them by
relay and choosing one outgoing edge to that exit per relay.
The far relay and gateway in each such offer are distinct
from that singleton's relay to Y and Y itself. The tests
of a horizontal path via the opposite *designated* gateway
when three direct tokens would remain use price exclusion
by two deliveries, with no assumption on other relay paths.

## Direct gateways at three empty exits

Each singleton has packed offers to all three exits. As in
four_almost.md this excludes near tokens. Suppose a directly
offered gateway G has two exits b,c. A singleton with direct
gateway A must have the third exit a by price six. If at least
two donors see G, none can use any different gateway to b or
c. Every donor seeing G must also see A since none can be a
singleton there. Every other donor can see only A. Hence all
five donors see A. If only one donor sees G, the other four
see only A. For any such singleton both its b and c horizontal
offers must use G. Otherwise match one with the direct G
offer and give a second delivery with the three others at A.
This contradicts disjointness within that packing. Three exits
at G are impossible by the singleton at A. Consequently, except
in the all-five case, every directly offered gateway has only
one exit. This includes all far donor sites when used as relays.

## Four or five common offers

Use four_universal.md and four_almost.md. When only one original
singleton is present simply choose its packing as in four_audit.md.
If the common gateway A belongs to a singleton take its exit a.
The transfer tests of those proofs when b has a T spare force
a hole at each packed b gateway B. Each singleton using A also
forces a hole at c or at its packed c gateway, distinct from
that B. Thus beyond r,a,A there is just one far hole H, at the
singleton or its b relay, since spares at both would solve by
the duplicated prefix there.

If c is also occupied in T, repeat at c. Each such singleton
then stands at H itself, as its two relays are distinct. Choose
one packing for the site. If c is empty, just one b gateway
hole remains anyway. This justifies the use of a common B in
those tests without assuming consistent assignments. In the
all-five case with no direct offer at b and at most two
singletons, every nonsingleton must see c as well as A.
The common c gateway cannot see b in this case. In the
four-common case a singleton at A forces all the direct
offers of the fifth donor L to agree with its corresponding
horizontal gateway, as in four_almost.md. In particular L
has either one gateway or two leading to distinct exits.

The final base experiments there need only one packed route
to the requested exit per reserve. In the common-relay
exception of four_almost.md, L is itself a singleton at B,
so B has only exit b. The common c gateway cannot equal B
or A. The walk from A to L through the chosen singleton's
b relay therefore still avoids that c gateway. No common
assignment on unused gateways enters these experiments.

## Two simultaneous matches

When two singleton donors at A have alternatives to b,c,
one can route one to b and one to c through **distinct relays
and distinct gateways**. Indeed retain both packed alternatives
per donor. If the chosen relays coincide, the shared relay
can use either outgoing edge. If the gateways coincide, either
incoming route can end at either exit. The crossing test of
prism_mixed_relays.py labels the four relay slots and four
gateway slots independently from four labels each and excludes
equality within a donor. For each donor the available paths
include every relay it sees in the list, followed by any
gateway offered there and any exit offered by that gateway.
All 20736 label pairs of lists pass. This applies to two
tokens at one site as well.

Use this test in four_balanced.md when V is a doubled claim
at c. In the second doubled-claim case the two chosen direct
matching gateways each have only their own exit, so distinct
matched gateways can be selected avoiding the respective
packed gateways. In the A,A,B,B case the direct B gateway
cannot be the packed c gateway. Nor can the selected direct
c gateway be the packed b gateway. This resolves both spare
conflicts. The balanced mixed case with six direct slots uses
only offers toward c, so has no crossing issue.

## The three-common mixed screen

In the A,A,BC,BC,BC case of four_mixed.md suppose neither
singleton has a b or c alternative through the corresponding
direct gateway. Use the crossing test above to match two BC
tokens. The chosen b gateway cannot be C since C sees only c,
and similarly at the other exit. Any rerouting in the test
uses just the original set of packed gateways, hence avoids
both B and C. Thus a matching alternative exists in failure,
justifying the extra reverse receipt there.

Extend the hole-label screen of four_mixed.py. The label −j
now denotes the directly designated gateway of exit bit j.
Allow an extra label −7 for a gateway not directly offered,
capable of serving as a blocker at any exit. A direct test
requires its exact gateway or its source. A horizontal test
accepts any far relay with that bit, its exact designated
gateway or −7. If both horizontal tests apply at one singleton,
each residual hole must be eligible for at least one of them
by disjointness of the two routes. As before the far label 7
is unrestricted, and labels can repeat to overestimate the
available blocking patterns.

Run python3 -B prism_mixed_relays.py. The 1716 comparisons
leave exactly the same six profiles as four_mixed.md. For
A,A,B,B,AB only the two exact designated gateway holes
survive. A c gateway cannot equal either one. In each of the
other five profiles all BC sites are still forced holes and
both alternatives of each A singleton require distinct holes.
The reverse receipts and final base experiment there thus
apply without changing a stock count. The singleton-only
profiles use arbitrary offers as in four_triangle.md,
four_two_columns.md and four_last_singletons.md. In the
extra-unit argument of the last note a sixth pair can see
only the designated C, which is already single-exit, and
both its alternatives are forced through A and B by price
seven. Keep the marked-predecessor correction of four_audit.md.

This proves the stated four-hole reduction informally. The
Python test concerns finite predicates only. The five-hole
case still has possible conflicts on horizontal gateways.
