# Four holes and two empty exits

OpenAI Codex. Informal prism argument under five_isolated.md,
pending independent review. Use the odd test of three_paths.md
with h=4 and exclude price six or less and two deliveries in D.
There are five pair tokens. Write r,a,b,Y for the four D holes,
where a,b are exits and Y is not. The root and both exits
have their usual meanings in both layers. A singleton will
mean a far token with just one gateway.

If there is no singleton use two_gateway_prism.md. Otherwise
the three packed paths of each singleton hit one nonroot hole
apiece, since a clean path would cost at most five. The direct
path and the two horizontal alternatives end in three distinct
exits, of which one, say c, is occupied. Thus Y is a far relay
or a gateway to an occupied exit. The packed prefixes to a,b
exclude any near claim, by price six. Exit tokens also solve,
so all five tokens are far. Spares at donor sites are always
separate from the original pairs, which can be dispatched first.

## A far hole or a direct token at Y

If Y is far then two singletons could send directly to Y
and follow either occupied suffix, costing six. If Y is a
gateway with a direct offer, every other singleton would
reach Y via a relay, combining with that offer for six.
Two direct offers to Y cost only five. Thus in either case
there is a unique singleton P, adjacent to Y, and four others
with at least two gateways each, none at Y.

Two different tokens with different occupied gateways to
the same exit deliver for six. Hence the four others must
all see one common A to a and one common B to b. Indeed a
token with two gateways to just one exit there would force
the other three to use only the other exit, impossible.
Choose the five-site bypass of width_five.md from an AB
donor with marks A,B,a,b,Y. With no mark or just A or B,
deliver along the path (in the latter cases starting directly
at that gateway with an AB receipt and its spare). The other
three AB donors use the opposite gateway or either if free.
With just Y, combine the prefix with P directly to Y and
use the three remaining AB tokens as before.

With just a, pair the AB prefix with P's packed offer at a,
which avoids Y by disjointness. If they intersect before a,
send P via its own prefix and along the AB suffix instead,
then match it with an AB token at A. This spliced path avoids
A,B since the only possible transit on P's prefix before the
gateway is far and the original AB path avoids A,B. If the
prefixes are disjoint, P's final gateway cannot be B. In
either case three AB tokens remain to use B. Interchange a,b
for the other endpoint.

## The live rows

Henceforth Y is a vacant gateway to c and no donor sees Y.
Each singleton has a packed horizontal route via a far relay
W to Y, and one via a different far relay S to the other
empty exit. Relays may depend on the donor. A donor with
two gateways to b would leave four singleton donors at A.
Use one of their packed b offers and choose the doubled
donor's other gateway to b. The remaining three at A give
a second delivery. The same holds swapping a,b.

Thus each donor has type A,B or AB, with one designated
gateway per directly represented exit. Let p,q,k be their
counts in that order with p ≥ q and p+q ≥ 1. The direct
counts are dA=5−q ≥ 3 and dB=5−p. Every token can reach
each empty exit directly through its gateway or horizontally
through an occupied relay and gateway, which need not be
the designated one. A horizontal route to a common relay
can always use one fixed outgoing edge for all its inputs.

Three direct offers at A give price seven, forcing T binary
with six holes including r. The holes include a,b. Indeed
at either exit the five offers give at least three receipts
at gateways by rounding each relay's count up after halving,
and hence two arrivals at the exit by rounding up again.
A D pair transfers vertically to exploit any T spare there.
After using one token vertically at its source the same proof
works if among the four remaining at least one offer is direct.

If dA ≥ 4, A itself is a T hole. Otherwise send one direct
token to A and transfer with its D spare. This reaches a in T.
The four others all reach their gateways separately, since
at most one is horizontal. Even without the spare at A this
supplies two arrivals at a in D. Likewise for B. Also when
dB ≥ 2 and B has a T spare all its direct donors must stand
at T holes, by transferring at any such donor over a spare
and using the remaining four offers. The symmetric rule
holds at A.

## At least three singletons, with both exits represented

Now m=p+q ≥ 3 and dB ≥ 1. Then c too is a T hole, since any
three singleton offers through their W relays give at least
two at Y and a D pair at c. Only two T holes remain.

Call a token suitable if its source has a T spare and, after
removing it, at least three singletons remain and at least
one direct token remains at each exit. Take a five-site bypass
from this source with the five nonroot T holes as marks.
Transfer at the source and follow the path in T. If a sole
hole is met, a second receipt there starts the suffix.
For a,b,c this comes from D by the counts above. For any
other hole J follow the same prefix in D using another token
at the source if available, or use the following construction.

The selected token shares a direct gateway G with another
token by suitability. If the prefix avoids Y, use this other
token via G to the selected source and then follow the
prefix to J, erasing loops. All D spares including the one
at the selected source are intact. Transfer with the spare
at J. If the prefix hits Y, instead supply two units at Y
from three remaining singleton tokens and follow the suffix
to J (or transfer at Y itself if J=Y). If a chosen W relay
would lie strictly after Y on this suffix, start at that W
directly from its token and omit Y. In every case there
is no other D hole on the needed segment.

If m=3, an AB donor over a T spare is suitable. Otherwise
A is a T hole by dA ≥ 4, and both AB donors stand at the
only other hole L. With q=1 the B singleton is over a
spare and B too has a spare, impossible by the direct test.
With q=0 choose any A singleton X. It and its W relay and Y
all have T spares since W sees Y and cannot be L. Transfer at
X and follow to c in T. In D use the other two singletons
and feed a third W offer via an AB donor to A, back to X
and on to its W. Three such offers suffice, using the intact
spares at A and X. Neither site is any W relay.

If m ≥ 4 and dB ≥ 2 every token over a spare is suitable.
If all sources are T holes, the three different types cannot
all occur, since distinct types require distinct sites and
only two holes remain. With k=0 and both types present those
two holes host all the sources. Thus W,Y have T spares.
Transfer one singleton receipt at W using its D spare,
then follow to c in T. The other four singleton offers still
give two at Y even with one depleted relay.

If dB=1 the four A singletons are suitable whenever over a
spare. Otherwise A is empty in T and they coincide at the
last T hole X. Use one packing at X with relays W,S.
Both W and Y have T spares. Transfer at W as just above.
In D feed one extra W offer from the fifth token, besides
the three remaining X tokens. If it sees A use A,X,W as
before. Otherwise it sees B and X's packed b offer must use
B, since a different gateway would deliver through b and
leave three via A. Use B,S,X,W, shortening if S is the
fifth donor. All these spares are available, and S differs
from W. The four W receipts again suffice.

## Five A singletons

Distinct W relays for two tokens give two receipts at Y
and leave three tokens via A, so fix a common W. All T
holes are r,a,b,c,A and one of W,Y. Indeed the same transfer
at W with four offers remaining excludes spares at both.
All donors and all S relays and b gateways have T spares.

Use n sufficiency on the base with holes r,a,b,A,Y,W and
three pairs chosen among the five donors, singles elsewhere.
Stop at the first pair on an exit, with acyclic ancestry as
in transit_cut.md. If that exit is a or b, replay the three
pairs in D, which has all the base spares, and transfer
the exit pair. For b, send one unused token vertically and
follow its packed b offer in T. For a send one unused token
vertically and on to A. Send the other to A in D and transfer
with the spare there, unused in the base. This gives the
second T arrival at a.

If the exit is another d, take an ancestry path and consider
the last of A,Y,W on it. With none or just W as last mark,
use one token, starting directly to W if needed, and send
three others via A. With A last, send two T units to A as
above and follow the suffix in T. If d=c, supplement this
arrival with the remaining three tokens through W,Y in D
and transfer at c. If Y is last, its output requires two
inputs in the base. At least one branch supplying Y uses
only one initial pair, since there are at most three leaves.
Its prefix avoids A,W by their vacant base stocks. Use one
token on that prefix and another via W to Y in D. Follow
the suffix, which avoids A,W and the prefix interiors by
acyclicity. The other three tokens use A. These arguments
work with repeated donor sites.

## One or two singletons

Here k ≥ 3. Fix a common W, since two different W relays
would give one delivery and leave three AB tokens. In T
the holes include r,a,b,A,B. Only B for p=2,q=0 requires
proof. In that case both horizontal b offers must use B
or one combines with a direct B offer and leaves three A
choices. If B has a T spare, all three AB tokens stand at
T holes. One of W,Y,c must be a hole as well, since a
single receipt transferred at W solves otherwise. W is not
any donor since it sees Y. Thus all AB tokens stand at one
hole L, and the A singletons have T spares. Each S relay
must be a T hole, since transferring at S reaches b in T
otherwise, with three AB tokens still available in D.
As S differs from W this forces S=L for both. Send one A
singleton vertically at its source and on to S, and the
other to S in D, transferring with the spare there. The
two units proceed via B in T to b, and the three AB tokens
provide the other arrival by transfer at b.

Again use n sufficiency with holes r,a,b,A,B,Y and three
AB pairs. A path from any of these AB donors to a avoiding
A,B,Y and all other exits cannot exist. Use that path and
one other direct A offer and send the other three through B.
The only exception to that assignment is p=2,q=0.
There use two AB tokens through B with one horizontal b
offer from an A singleton. The other singleton matches a
via A. If the horizontal relay lies on the path, instead
send that singleton directly to the relay and along the
path suffix. All three AB tokens now remain for B. The
same argument with names exchanged excludes b. Hence the
first base pair cannot be at a or b. Both arrivals would
have to use an internal base hole, but two arrivals from
three initial pairs allow only one merger.

For an occupied first exit d inspect the last of A,B,Y on
any ancestry path. With none, use one AB token on the path
and three remaining direct tokens at one gateway. With A or
B last start directly there using a donor of that singleton
type if possible, otherwise an AB donor. Three others use
the opposite gateway. Thus Y is last. Both inputs needed
at Y must pass W. Indeed, take an ancestry prefix avoiding W.
If it avoids A,B use that AB prefix and a singleton through
W to reach Y, then use the c spare for a delivery. The
remaining three tokens have a common direct gateway. If it
visits A or B start directly at the last such site and use
its suffix to Y. Use the other singleton via W, leaving
three AB tokens. More explicitly if the two singletons both
see A and the last site is B, start from an AB donor to B
and leave two AB and one A donor for A. With only one
singleton start from an AB donor to the last site, leaving
three AB tokens. All prefixes stop before any exit.

Thus two outputs are needed at W, since ordinary vertices
after W cannot increase the number of traveling units.
Three inputs to W are necessary and sufficient with its
spare, consuming the full loss budget before Y. Replay
these prefixes from the three AB tokens in D. If Y and c
have T spares, transfer twice at W and follow through Y,c.
If Y is the last T hole, W and every donor have T spares.
Add a singleton transfer at its source and send to W in T.
Four T units at W give two at Y and suffice via c. If c is
the last T hole, instead send twice from W to Y in D and
use the c spare to transfer at c. A singleton vertical at
its source follows W,Y in T for the second arrival.

The arithmetic, direct assignments and local transfer tests
in four_two.py are exact Python checks only. The routing and
the extraction from the base remain informal.
