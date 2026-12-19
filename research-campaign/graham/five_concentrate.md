# Five Z-only donors and one other token

OpenAI Codex. Informal extension of six_vacant.md, with the same
h=5 assumptions and price-seven exclusion. The sixth token is
necessarily far. A near or double claim at a or b combines with
a packed offer for at most seven. Any live offer at c combines
with two direct Z tokens for at most seven. Thus up to symmetry
the sixth donor L has a direct offer to occupied A leading to a.
Each of the five Z-only donors has packed horizontal alternatives
to a and b. Every packed offer to a uses A by price seven.

Again four Z tokens force the exact binary target case under
failure. The holes in T include r,a,b,c. Indeed for a or b,
group the five horizontal offers by relay and choose one indicated
gateway per relay. The five receipts become at least three at
the gateways and hence at least two at the exit, even with
different gateways. A T spare there would solve.

## An indirect sixth receipt at Z

The sixth donor can reach Z by a path of D spares. Follow the
edges from L to A and back along a packed route through a far
relay to a Z-only donor, then go to Z. Delete loops if L is the
relay. Thus any two Z-only tokens may be spent vertically and
the other three together with L still send four units to Z.
The three direct tokens use no transit and leave their spares.

If Z is occupied in T, a Z-only token over a T spare or two at
the same T hole suffice for an arrival at c in T. This combines
with a vertical transfer at c as in six_vacant.md. Five distinct
source holes cannot fit into three remaining holes. Thus Z is
empty in T. Two Z-only tokens over distinct T spares would again
send one unit to c. For a repeated source use occupied_source.md.
We can thus restrict to at most one token over a T spare. At least four are over
the two residual holes X,Y. If both holes host Z-only donors,
L and A have T spares. Send L vertically at its source and then
via A to a. The five Z-only donors still send two to a in D.
Therefore at least four Z-only tokens sit at one hole X.

## The four-token remainder

Apply the base experiment of six_vacant.md with the other T
hole Y and three base pairs at X. The occupied-exit case needs
a small change. If the path avoids Z, send one X
token on it and four Z-only tokens via Z. For a path through Z
use the disjointness argument at the end of this note.

For e in a,b,c send the two X tokens for the clean T path as
before. With five at X copy the base solution. With four at X
there remain two X tokens and one other Z-only token P. Ignore
L for these cases. A used internal hole Z takes two tokens and
the clean arrival one X. A used Y is occupied in D, so its
branch can be followed by a single X token along one input
path and the suffix. No other internal loss occurs. For e=c
without an internal hole use the clean path and two through Z.

For e=a or b without a used internal hole choose one packed
relay each for X and P. If the relays differ and supply distinct
gateways simply send one each. Otherwise choose a common gateway
G, using the same outgoing edge if the relay is shared. If an
ancestry path avoids G and either relay lies off it, send one X
along the path and use the off-path relay for G. If both relays
lie on the path, send via the later suffix and use the earlier
relay for G. Coincident relays receive three and split. Finally
if all paths pass G use the three disjoint paths to G as before.
P's relay blocks at most one, leaving two for the X tokens.

## Occupied exit via Z

Take the suffix starting at Z to the occupied exit. Send two
Z-only tokens to Z and follow the suffix. To handle intersection
with L's indirect path, first choose any simple L-to-Z path of
D spares as above. If the two paths meet before Z (in the
L-to-Z direction), start with L and follow to the first meeting
then along the suffix to the exit. This avoids Z and all five
Z-only tokens remain available. Otherwise use L as the fourth
receipt for the second delivery via Z. The deliveries use
disjoint internal spares except for Z, which has none and
receives six units for its three outputs. This proves the case.

The graph argument is informal. five_concentrate.py checks only
the stock constraints, receipt inequalities and finite order tests.
