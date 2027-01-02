# A common gateway at four holes and three empty exits

OpenAI Codex. Informal argument under five_isolated.md.
Assume h=4 and all nonroot holes of D are exits a,b,c.
Suppose the five tokens are far, all see A leading to a,
and at least one singleton X sees only A among gateways.
The packed alternatives of X through distinct far relays
lead to b,c. Indeed their other gateways are occupied and
an occupied exit would solve for five. We exclude price six
and any two deliveries. Other donors may see more gateways.

Three donors at A force T binary with six holes as usual,
including r,a,A. The last hole assertion uses all five
donors to transfer three vertically at A.

## Both other exits are T holes

Suppose b has a T spare. Each singleton has a path X,S,B,b.
The final gateway B is empty in T, since a receipt in D
transfers with its spare and otherwise proceeds to b in T.
Any direct b offer must use this B or it combines with the
X offer to make a D pair at b. At least one T hole lies at
c or a c gateway by the same transfer argument. This leaves
just one more hole H.

For each singleton X the sites X and S cannot both have T
spares. Otherwise transfer at X to reach B in T. A different
token can use the D spares on A,X,S,B to reach B and transfer
there. The two T units at B then solve through b. Thus H
must be X or S for every singleton. In particular every
singleton uses the same B, by the hole count. Also either
all singletons stand at H, or all S relays equal H, since a
singleton cannot be an S relay.

If any donor directly sees B, transfer one such receipt at
B in D. With H=X, a singleton receipt transfers at S with
its D spare and reaches B in T. With H=S, transfer one
singleton vertically at X and on to S. An additional token
feeds S in D via A,X and transfers there. Either way two
T units at B solve. Original donor pairs never require their
own spares for dispatch.

Suppose instead that no donor sees B directly. With at least
three singletons and H=X transfer two at X, follow via S to
B and transfer a third through S,B in D. With H=S, send one
singleton vertically at its source and one through S in D
to transfer there. These supply a T receipt at B. Another
singleton reaches S in D and an additional donor via A and
that singleton's source supplies a second receipt. Even
without the spare at S these can reach B and transfer there.

Finally with at most two singletons and no direct offer at b,
at least three donors see c directly. They use the same C by
price six. The three give a D pair at c, so c is a T hole,
leaving C and its donors occupied in T. Indeed none of these
donors sees B or is a singleton. Transfer vertically at one
of them to reach c via C, and use two other direct offers
and a singleton's packed c route for a D pair there. Thus
b must be empty in T and so must c by symmetry.

## Six base holes match T

Any path from a donor to an occupied first exit gives two
D deliveries. Use one token on that path and the other four
at A, even if the path consumes the A spare. Thus every
path from any donor to the first exit ends at a,b,c.
Write J for the last T hole beyond r,a,b,c,A.

Put singles off the six T holes and three pairs chosen from
the five donors on the base. These n pebbles solve. Take
an acyclic ancestry of the first pair on an exit, as in
transit_cut.md. Both arrivals use at most three initial
pairs altogether. Hence at least one arrival has a clean
path from a donor to that exit, avoiding internal T holes.
It may start at a hole since a pair injects without a spare.
Replay the base pairs in D when needed. All base spares
exist in D and the additional spares at A,J remain intact.

If the first exit is a, follow the clean path with one donor
in D up to the first neighbor and transfer with its D spare.
The T path from there gives one at a. Three other donors via
A in D supply a pair to transfer at a, since the first
neighbor on the clean path is not A.

If J is not a donor site, all donors have T spares. Use any
three base tokens. For either other exit, transfer the two
D arrivals there. The two unused tokens supply two T units
at A, one by a receipt and the spare at A in D and one by
transferring at its source and sending to A in T. If that last
source is already on the clean path, simply follow its suffix
in T instead. Otherwise use the two units at A to send one
to the start of the clean path, and follow it in T, using
its intact spares.

If J is a donor site choose as the two reserves a singleton
X and a donor at J when these are distinct. Replay the base
pair at b or c in D as before. Transfer X vertically and
follow its packed T path to that exit. If its relay is J,
transfer the reserved token at J as well. If X itself is at
J, reserve X and any other token instead. Transfer X at J,
and send the other token through A in D back to J. Its spare
and the one at A were reserved by the base holes. Transfer
the receipt there too. Two T units at J can now follow the
packed path through occupied relay and gateway. This works
also when both reserved tokens stand at J.

The local budgets in four_universal.py are exact Python
checks only. The graph theorem remains informal.
