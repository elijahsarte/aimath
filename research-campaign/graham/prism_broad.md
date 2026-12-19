# Independent choices at gateways with at least five exits

OpenAI Codex. Informal extension of prism_local.md with the same
dependencies. Call a single-gateway far site broad if its gateway
has at least five exits. Keep the requirement of the three packed
paths including the direct path at each such site individually.
Require simultaneous choices for sets of at most six **other**
single-gateway far sites only. Then 2n pebbles still suffice at
the prism targets above r.

Use prism_local.md for the cases outside four and five holes,
which only need individual paths. In these two cases use its
configuration D and call an original far pair whose site has
just one gateway a singleton. When no singleton is broad,
choose exits as there. At h=4 the extra unit might be at a
broad site and then needs no choice. Its packing is requested
only in four_last_singletons.md with all three nonroot holes
at exits. It would form a pair with the D spare and solve in
the reverse compression via an occupied gateway and occupied
exit for four, leaving at least n.

## A broad singleton

Let its gateway be Z. At least one exit of Z is occupied in D
since at most four nonroot holes exist. Thus Z itself must be
vacant. Otherwise the singleton reaches r for four. No other
token can offer Z directly since two solve for five. Nor can
another singleton use Z via an occupied far relay in any packed
path. Send its pair to the relay, then on to Z with the relay
spare. The broad donor sends directly to Z. Its occupied exit
allows a delivery for six regardless of the proposed packed
exit. Donor pairs and transit spares are separate.

At h=4 there can be no other singleton. Each of its three
internally disjoint paths would need one of the three nonroot
holes, since an unblocked path delivers for at most five. In
particular its path through Z would have an occupied relay.
Hence choose just the broad singleton's packing. The extra
unit case with three empty exits cannot arise.

## At h=5 with at most two empty exits

Suppose there is another singleton. Each occupied gateway offers
only empty exits when seen directly by a far token. A token
at a gateway also needs an empty exit. At most two such tokens
can claim each empty exit, by price seven as in five_low.md.
Tokens without a claim see only vacant gateways, each of which
can receive at most one direct token if it has an occupied exit.
With no empty exits there are at most four tokens.

With one empty exit at least four tokens need vacant gateways,
but there are at most three vacant gateways. Hence one is
assigned at least two tokens and has only the empty exit.
It cannot occur on a packed path ending at an occupied exit.
Of the other singleton's three paths at least two end at
occupied exits. Each must hit a non-exit hole other than Z,
since Z alone on such a path is impossible by the earlier
argument. Only one eligible hole remains, a contradiction.

With two empty exits there are at least two tokens needing
vacant gateways, so the non-exit holes are Z and a gateway Y.
The other singleton needs a path to an occupied exit. This
path must go through Y as Z is excluded and all far relays
are occupied. Now Y too can receive only a single direct token,
and both gateway slots must be used. The remaining four tokens
fill two slots apiece at the empty exits. They are all far,
as a token at a gateway would isolate its exit. They cannot
offer distinct gateways per exit by price six with the other
token there, or offer two exits by the full slot count. None
sees Z or Y. Thus each is a singleton. A packed path to an
occupied exit via Y combines with its direct token for six,
the final contradiction. In all these cases if the broad
singleton stands alone we may simply select its paths.

## At h=5 with three empty exits

The only non-exit hole is Z. Choose an occupied exit for Z.
The other five tokens have direct claims at the three empty
exits via occupied gateways. A token at a gateway, or a far
token with two gateways leading to the same exit, would isolate
one exit. The other four tokens would have to be singletons
as in the preceding argument. Each singleton needs three distinct
exits without passing through Z. Its packed path to the isolated
exit would combine with the isolating token for at most seven.
For the double offer use whichever gateway differs from the
packed one. Hence no isolation is possible.

For clarity, make the arbitrary choice of one exit per ordinary
gateway before applying the isolation argument. If a different
singleton has a packed path directly to the isolated exit,
its direct offer already combines with the isolation for at
most six. Otherwise use its horizontal offer as above.

All three exits are used under this choice, each by one or
two direct tokens. The five ordinary tokens have five or six
incidences. At least four are singletons since no ordinary
token sees Z. Every exit has one designated gateway among
the direct offers by price six, and these three gateways are
distinct under the choice. A singleton's direct gateway cannot
have a second exit. The direct offer assigned to that exit
comes from another donor and a different gateway, solving for
six with the singleton. Thus its individual packing uses its
chosen direct exit. Each of its two horizontal alternatives
meets an exit directly offered by another token, so it must
use that exit's designated gateway by price seven. This also
applies to both alternatives of the broad singleton. Its
direct route can use the chosen occupied exit at Z. Thus
the choices work simultaneously, as needed in five_spare.md.
Four empty exits are impossible since Z is vacant.

## A strict example

Use six exits, root r, gateways G,H,A,B and six auxiliary
gateways. Join r to the exits and make the exits and gateways
cliques separately. G and the auxiliaries see all exits.
A sees exit 1, B sees exit 2, H sees exits 1 and 2 only.
Make a far clique of eleven relays, two indexed
by H, three apiece by A and B, and one each by three different
auxiliaries. Each relay sees G and its indexing gateway.
Add far sites X,Y adjacent to G and one another. Join X to
the relays indexed by H,A and Y to those indexed by H,B.
There are no further edges.

Both X and Y have individual packings using exit 3 at G.
Only X,Y are single-gateway far sites. For a common choice,
X needs H at exit 2 while Y needs H at exit 1. Thus even
the two-site restriction in prism_local.md can fail.

As in prism_local.md, four original pairs solve every target
since G is adjacent to everyone except r and itself. With
at most three pairs there are at most six holes including the
target. Removing any five other vertices keeps the graph
connected. The exits, gateways and relay clique remain linked
by six disjoint edges at each boundary. Each of X,Y has six
neighbors among G and the relays, and the root has six exits.
Thus a pair reaches the target through occupied vertices.

Run python3 -B prism_broad.py. This tests the graph example
and the small incidence counts, without formalizing the graph
proof or the earlier reductions.
