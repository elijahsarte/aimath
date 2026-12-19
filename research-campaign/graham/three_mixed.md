# Spread with extra live or vacant offers

OpenAI Codex. Informal extension of three_spread.md. Keep
the assignment A,A,B, allowing extra offers at A,B,Z among
the live donors. No three donors can offer the same live
gateway. The reverse-route observation and the holes r,a,b,c
are unchanged. In particular the direct A offers still require
a blocker. Write X for a Z-only source.

## Some live donor is a singleton

By exchanging columns and reassigning an AB donor if necessary,
first treat the case with a singleton in the doubled column A.
A singleton B with no AB donor and two AZ donors is treated
below. To block a B vertical solution one needs B or its donor
empty in T. Indeed after removing the B token there are three
Z-only horizontal offers and one from the A singleton. The
other A token supplies a fifth via A,R,X,S with R,S the packed
a,b relays from X. If that token sees B directly use that
instead. If R is one of the four b relays, use R itself as
the fifth relay via A. Otherwise shorten loops if necessary.
The spares used to reach the fifth relay are then separate
from the four relay spares.

Exactly as in three_spread.md, Z is empty in T, every X has a
T spare, and there is one blocker per live column. If an A
donor over a spare sees Z, send it and one X vertically to Z.
Two remaining X tokens and the reverse routes from the other
A and B suffice in D. Otherwise take the singleton A donor if
over a spare. Its packed c path works as before except that
the far relay W might be the b blocker, a B donor also seeing
Z. (If the singleton is over a hole, both A donors are at that
same hole.) In this exception B itself has a T spare. The
singleton's packed b relay differs from W and has a T spare,
so transfer the singleton vertically and follow its b route.
Three X and the B donor suffice in D.

When both A donors are at their common hole L the last argument
of three_spread.md works even without a packed a offer from the
B donor. Use B,S,X,L as the third input to L, choosing the same
X as for the T move. Shorten if the B donor is S. Both other
X tokens can use L since every packed a relay is forced to be
L. All three inputs use its original D spare only at the last
rounding. The B donor cannot itself see A by price seven.

## Two AZ donors

Assume both A donors see Z but neither sees B. The B donor may
see Z. If Z has a T spare, a vertical move at any occupied
Z-only or AZ source solves using four remaining direct offers
to Z in D. Hence the residual holes must be two distinct Z-only
sites and a common AZ site L. The B donor and both live gateways
are over spares. If the B donor sees Z use its vertical move.
Otherwise use its packed a route vertically. Only L can block
its relay since the relay sees A. In that case transfer an AZ
pair at L as well. Three Z-only and the other AZ token still
supply a pair at a in D.

Now Z is a T hole. Any AZ donor over a spare solves by sending
it and one Z-only token vertically and using two Z-only and
the remaining A,B reverse routes in D. Thus all AZ donors
occupy holes. At least one Z-only source X has a T spare.

If A is over a spare, try the vertical a route from X. When
its relay is an AZ site, transfer that donor as well and use
the reverse B route of the preceding section to make a third
horizontal input in D. More explicitly if the other two
Z-only offers use different relays they already give two
receipts. If they share a relay, send the B token via B,S,X
to the a relay of X. Choose S from X. If S is the shared
relay itself, send the B token to it directly via B instead
(or start there if it is the B site). This gives three inputs
with spares at all used relays. Thus under failure the relay
of X is a hole distinct from the AZ donors.

We are left with both AZ tokens at L and the second hole H
equal to A or to a packed a relay seeing A. The B donor has
a T spare, as does B. A B donor seeing Z solves by transferring
with X and using four direct Z offers. For a singleton B donor
take its packed c route vertically. If unblocked up to the
gateway, a live gateway solves immediately, and for Z add a
vertical Z-only token at a site different from the relay. All
Z-only sites have T spares here. Four direct offers remain.

Thus its far c relay is L or H. If L, both AZ donors have
horizontal b offers via the B donor itself. Use five horizontal
offers in D and transfer the B token vertically via B. If H,
then H is far and A has a T spare. The B donor's packed a
relay differs from H. Send the B token vertically to a,
supplementing at L if necessary as above.

These cases suffice. If an AB donor occurs, the other two
live donors cannot see both live columns or a third offer
would occur. Either one is a singleton, which can be placed
in the doubled column, or they see AZ and BZ. In the latter
case both live columns require a blocker by the direct vertical
test with the AB token counted in either column. Spread again
forces Z empty and all Z-only sites occupied in T. Each of the
AZ and BZ tokens over a spare solves by transferring with X,
using the reverse routes of the other two live donors. Both
cannot be at holes since the AB donor would then be over a
spare with both gateways free. This finishes the spread case,
subject to independent review.
