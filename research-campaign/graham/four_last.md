# The last concentrated four-token case

OpenAI Codex. Informal continuation of four_fixed.md. Z has a
T spare, X has none. Retain four pairs at X and live pairs at
L,M seeing A, at least one singleton. Use packed routes X,R,A,a
and X,S,B,b. The residual T holes other than r,a,b,c,X are two.

## Forcing adjacency

Two X pairs transferred vertically at X reach c via Z in T.
Thus the two other X pairs and L,M cannot together reach c twice
in D. This excludes either live donor seeing Z (the other can
use A,R,X), and excludes any live packed c route via an occupied
gateway (combine it with the two X pairs via Z). Write W for
the far relay of either live c route via Z. Unless W is X or R,
the other live token can take A,R,X to Z independently. If one
relay is X and one R, use both. If both are R, apply the last
paragraph of the two-free-choices argument in four_same.md with
u=X. Explicitly, a live b relay V different from R connects to
X via S if V=S or their b gateways agree. Otherwise the two b
routes deliver independently and three X plus one direct live
offer deliver at a. Thus both L,M are adjacent to X.

## A live site Y empty in T

Write J for the other residual hole. Use base holes r,a,b,c,Z,J
and three added pairs at X. For an empty first exit copy the
clean path in T with two X pairs as in six_vacant.md. Supply the
missing spare at Y if needed by one original live pair transferred
vertically. Replay in D using the other live pair directly into
X with its spare. All internal D spares of the base are intact.

For an occupied first exit, any ancestry path avoiding Z gives
one D delivery, leaving three X and a live pair through X for
c. If the path touches a live site, start there instead with its
original pair when the suffix avoids Z. Otherwise suppose every
path uses Z. No path after Z can hit J since two serial empty
sites require four X inputs (all flow entering J descends from
Z, whose output is at most one). Nor can it hit Y by the suffix
test. Send four X pairs to Z in D and transfer twice there.
Follow the suffix in T to the occupied exit, which has a T
spare as well. If the endpoint itself is Y the same suffix
test in D applies.

## Both live sites occupied in T

Then A is empty in T by the direct vertical test. Each live b
route must hit the last hole J before b, since transferring that
live pair leaves five horizontal offers in D. In particular J
is a b relay or b gateway. The live b relays cannot be X.

Every path from X to a first exit meets A,J or Z. Otherwise
transfer one X receipt at its first far neighbor using the D
spare and follow in T. Supplement c by three X and one live via
X, or a by three X via R and two direct. For b, if the depleted
neighbor differs from S, three X via S give two receipts, and
the two live offers give at least one more even if one relay is
depleted (if split, the other retains its spare). If S itself
is depleted, S differs from J and cannot be a live b relay
unless J is a gateway. In that latter case if a live relay is
S, send that live pair vertically and follow the clean suffix
from S in T, leaving five offers in D. Otherwise send four via
S by routing one live pair through X, and the other through its
own fresh relay. Three receipts distributed over occupied
gateways always suffice. The same vertical live test excludes
any clean suffix from a live b relay distinct from J to b.
For other empty exits from such a relay a live vertical move
leaves four X for c or four horizontal and one direct for a.

Thus X,S,B,b hits J. Use the base holes r,a,b,c,J,Z, leaving
A occupied. For an occupied first exit use its last blocker.
At Z two X pairs suffice via vertical transfer there. At A one
live pair via A and one X via R suffice (if R=J use the live
vertical route to A instead for the second unit, using the other
live pair). At J=S use one X receipt with the D spare and one
live vertical move via its b relay S. At J=B use one X via S
and a vertical live via its relay V. If S=V send three X to S,
transfer twice and add the live vertical input at S. With its
T spare this sends twice to B. Suffixes avoid used T prefix
interiors by the clean path tests, including the immediate
solution from a live site to an occupied exit.

For an empty exit apply the loss argument of four_barrier.md.
With two outputs from A, its three internally disjoint prefixes
are nondirect. Transfer one X receipt at each first neighbor,
continue in T to A and supplement with a live pair via the D
spare at A. With A and Z use the preceding constructions.
With A and J=B use the three base prefixes directly. All three
are nondirect since X sees only Z. One reaches A, two reach B.
Transfer one X receipt at each first neighbor, continue in T,
and add the second A input by a live pair via the D spare at A.
This avoids a failed alternative using the packed routes: when
L=R and V=S the vertical path from L through S competes for
both relay spares. Funding each conflict separately costs six X.

Finally with A and J=S, send one X receipt to S and transfer
with its D spare. Transfer L vertically and on to S since its
b relay is S. Supply A via M with the D spare at A and via
an X receipt transferred at R. If R=L, send three X receipts
to R instead and transfer twice there. With the live vertical
input and T spare this makes four at R, enough for both S and
A. In all cases the two disjoint suffixes run in T, giving
the needed pair on the exit. This finishes the informal lift.
