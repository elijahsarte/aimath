# Two separate cuts for a vacant two-exit gateway

OpenAI Codex. Informal lemma in the prism test of three_paths.md.
Assume h=5 and D holes r,a,b,c,Z, with exits a,b,c and a
gateway Z to exactly a,b. Suppose at least four of the six
tokens see only Z. Require three internally disjoint paths
of length at most four including a shortest path only from
far sites with a unique shortest path. Then the test succeeds.

Call a,b the first class of exits and c the second class.
Write d for the number of Z-only tokens. Assume failure.
A delivery costing at most seven solves cheaply. Hence
all remaining tokens have live offers at c, possibly also
seeing Z. Indeed a live offer at a or b would match two
direct Z inputs. A live offer includes a near claim.
Four direct inputs at Z cost eight, so T is binary with
seven holes by reverse compression as in width_five.md.

A route stops at the first exit. Call it clean if it avoids Z.
Its cost in transit spares excludes the starting token and
the final exit. An initial pair and the transit spare at
the same site may be used independently.

## Routing the live inputs

When d=4 the two live donors use one common occupied
gateway C to c alone. They are far since any near claim
would match cheaply, as would two different live gateways.
There are routes from these two tokens, one to Z before an
exit and one clean to a or b, with disjoint transit spares.

Indeed if both see Z then treat all six as direct below.
Otherwise at least one sees only C. Each C-only donor has
two packed alternatives via different far relays and
different gateways to a,b. Neither ends via an occupied
exit by price five. The first relay must be far since C is
the only direct gateway and the alternatives avoid C.
At least one alternative avoids Z. Thus if one token sees
Z directly choose it and the other's clean alternative.
If some alternative uses Z, take it together with a clean
alternative of the other donor. If the two relays coincide,
exchange the assignments. The donor of the Z alternative
can use its other relay to reach a or b, and the other
donor can still use the shared relay to Z.

If neither donor has a route to Z among its alternatives,
choose clean routes to opposite exits. With the same relay
conflict use the same exchange, since the two clean
alternatives from a single donor use distinct gateways.
Such disjoint routes solve outright with four direct
Z inputs matching the arrivals.

When d=5 the live token L can reach Z before any exit.
Otherwise remove the exits and r. Its component is disjoint
from the Z-only donors. It has a route to a first exit
other than c, since otherwise c separates L from r and
putting holes at c,r and an extra pair at L contradicts
n sufficiency. An occupied exit solves together with four
direct inputs. Take a path from a Z-only source
avoiding Z by the same one-vertex separation argument.
Its first exit is occupied, a,b or c. In the first
case one token solves, leaving four direct inputs. At a,b
combine it with the clean route from L, then match both
arrivals by four Z inputs. At c match with L's direct
offer and solve again by four Z inputs. All these arguments
use the disjointness of the two components.

## Clean paths and the flow exchange

No clean route to an occupied exit can exist. If it starts
with a live token, four direct Z inputs remain. From a
Z-only token, when necessary use one of the live routes to
Z to supplement the other three direct inputs. If this
route meets the clean route before Z, the live token itself
has a clean route to the occupied exit. Nor can any route
to an occupied first exit go through Z. Take the suffix
from Z. All the prescribed live routes avoid this suffix
after Z or they could shortcut to the occupied exit. With
six inputs at Z use two to start the suffix and four to
deliver again. For d=4 with only one prescribed live route
to Z, use two of the five inputs to start it and two more
to match the prescribed clean arrival at a or b.

Fix either class. Two clean routes ending in this class from
different tokens with disjoint transit spares are impossible.
To see this, build the network of transit_cut.md with six
unit injections entering after the unit transit arcs,
absorption at Z or at the chosen class, and capacity six
on ordinary arcs. Exclude r and all other exits. There is
an integral flow routing all six, at most one to the class.
Use the routes above for a,b. For c with d=4 send one
live token via C and the other to Z. The route to Z is
direct or via a far relay, hence avoids C. For d=5,6
all six can go to Z.

If the two clean routes exist we can route all six with
exactly two to the class. In detail, identify the class
exits as one sink. Regard Z as an additional source by
allowing its incoming flow to decrease along reversed
arcs. In the residual network with injections frozen,
augment from Z to the class one unit at a time. If no
such path exists before two arrivals, include a common
injection source and allow backward injection arcs.
A difference with the two-route flow is a residual flow
with positive surplus at Z and deficits at the class
and possibly at the injection source. Thus there is a
path to the class, which cannot traverse the injection
source since all injections were saturated. This proves
the exchange. Cancel any cycles and decompose into six
routes. Four Z receipts match both class-one arrivals
or deliver independently of the class-two pair. In
either case D delivers twice.

## Two reserved pairs

For either class, the clean network without Z has a cut
of capacity at most one. Hence after reserving **any two**
tokens there is a D pair at some exit of the other class.
Indeed among four remaining tokens take three excluding
a cut injection if necessary. Put singles off the five D
holes and a sixth site J, using the cut transit site when
one exists, otherwise any additional nonexit such as a
Z-only source. Add the three pairs. The mass is n.
Use transit_cut.md up to the first pair at an exit.
No occupied D exit is reachable. One of the two arrivals
at the chosen exit uses just one starting pair, so avoids
Z and J internally. This excludes the class of the cut.
Replay in D without using either reserve. Vertical transfers
of reserves at their sources are therefore harmless.

T has holes at r,a,b,c by the four direct inputs and the
replay. A spare at Z would solve. Among the d≥4 direct
Z-only tokens at least one stands at a T spare, or two
stand at the same T hole. Transfer one or two there and
send to Z, reaching whichever of a,b the replay supplies
in D. Thus Z is a T hole. By the same replay two Z-only
tokens over T spares at distinct sites would solve by
sending both to Z in T. Name the final two T holes I,J.

## Four direct tokens and two live tokens

Use this paragraph for d=4 unless all six see Z. The last
gateway A on the prescribed clean live route to a,b must
be a T hole. Otherwise follow that route in D, transfer at
A with its spare, and match at the exit with four Z-only
tokens. Also C is a T hole. Otherwise one live donor at a
T spare, or two live donors at one T hole, start vertically
and follow C to c in T. This matches the replay at c.
There is only one hole left after accounting for A, and
A is distinct from C and from both far donors.

The cut for clean routes to c must be C since the two
different live tokens can both reach c through C alone.
In particular a Z-only donor x takes a bypass marked
Z,a,b,c,C. It reaches a or b, avoiding Z and C. Transfer
at x and follow this route in T. If A intervenes, use
the clean live route in D up to A and transfer there.
This supplements the arrival at A in T. Three other Z-only
tokens and the other live route to Z supply the matching
D pair at the chosen exit. The two live routes use
disjoint transit spares.

## Five or six direct tokens

Use this paragraph also if d=4 but all six see Z,
counting all six as direct. The possible single remaining
token L can reach Z. Thus after reserving any two direct
tokens either exit a,b can be matched by four receipts
at Z. A T hole with two direct tokens would solve.
Take a bypass from it marking Z,a,b,c and the other hole.
Transfer both tokens there and proceed to the first exit
in T, matching by the replay at c or by four Z receipts.
Therefore at least three direct tokens stand over T
spares and all at a single site x.

There exists a clean route from x to a or b. Use a bypass
marked Z,a,b,c and the cut transit site for c if any,
omitting x itself. A cut injection cannot block the
multiple tokens at x. Every such clean route must visit
both I,J internally. Otherwise transfer at x and follow
in T. At a sole internal hole duplicate the prefix in D
from another x token and transfer with the D spare there.
Four inputs at Z still give the match. Indeed if L's
route to Z meets this prefix, including its last site,
use L along its route to first contact then follow the
remaining prefix to the hole, freeing the second x token.
The four remaining direct inputs now suffice.

Name the holes I then J in order on one clean route to
a,b. Take a new bypass from x marked Z,a,b,c,I. It
must reach c and it avoids J too. Otherwise splice the
prefix to J to the first route's suffix, erasing loops,
giving a clean route to a,b avoiding I. Hence transfer at
x, follow the new route in T and match by the c replay.
This finishes the informal graph proof.
