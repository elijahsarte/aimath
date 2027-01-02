# Four of five tokens share a gateway

OpenAI Codex. Informal argument under the prism hypotheses of
five_isolated.md. At h=4 let the four holes of D be r and the
three exits a,b,c. Assume there is a singleton, a far token with
only one gateway. Its three packed routes end at a,b,c since an
occupied exit solves for at most five. Thus every token is far.
A near claim combines with a packed route for at most six.
Exclude price six and any two D deliveries throughout.

Suppose four tokens see A leading to a, leaving a fifth token L.
If all five share a gateway, use four_universal.md. No token can
see a different gateway to a, by price six. Three direct offers
at A force binary T with six holes including r,a.

## The common gateway is vacant in T

It suffices to give L a route to a, possibly ending via A,
with far and gateway interiors only. Transfer one of the four
direct receipts at A with the D spare. If A has a T spare this
reaches a. The remaining three direct receipts and the route
from L give two arrivals at a in D, even without the spare at
A. Transfer the pair there. This works also when an original
donor site is a transit vertex, since pairs are separate from
spares and dispatch can precede transit.

For L a singleton take its packed route. Otherwise fix a
singleton X at A. Label an exit directly seen by L as b.
The packed route X,S,B,b must use the very gateway B offered
by L. A different gateway would let X and L reach b twice
and leave three direct tokens at A. Thus the reverse walk
from L via B,S,X,A to a works after erasing loops. This
also proves that L cannot have two gateways to one exit,
so a nonsingleton L has direct offers to b and c.

## A singleton among the four

We first force b,c empty in T. Suppose b has a T spare. The
argument of four_universal.md for this case still works, as
follows. For every singleton X at A its packed X,S,B,b forces
a hole at B by transferring there. All direct b offers must
use B or give a D pair at b. At least one T hole is needed
at c or the packed c gateway. Also X and S cannot both have
T spares. Otherwise transfer X vertically and follow to B.
Another A token uses the D spares at A,X,S,B to transfer
there too. The two at B in T solve via b.

Thus besides r,a,A,B and the c-side hole there is exactly one
hole H at X or S. The same B works for all A singletons, and
either they all stand at H or their b relays all equal H, since
an A singleton does not see B. If there is a direct b offer,
transfer it at B. For H=X transfer one singleton receipt at S
and use its T spare to reach B. For H=S transfer at X and send
to S in T, then transfer a receipt at S in D via A,X from
another A token distinct from the direct b offer. Both cases
supply the second unit at B in T.

With no direct b offer and at least three A singletons, use
the triple construction of four_universal.md. For H=X two
transfers at X reach B via S in T, and the third singleton
uses S,B in D to transfer at B. For H=S use one singleton
vertically to S and a second to transfer there, giving a T
receipt at B. The third singleton and a fourth A token via
A and the third source put two more at S in D. Even without
the spare these reach B and transfer. With at most two A
singletons and no direct b offer, all other tokens directly
see c, at least three through one C. Thus c is empty in T.
The donors to C and C itself have T spares since H is either
an A singleton or a b relay and neither sees C as a donor
in this case. One vertical donor reaches c in T. Two more
direct offers and the packed c route of an A singleton reach
c twice in D. This eliminates a spare at b and by symmetry c.

## The sole singleton is L

Let L see B leading to b. Of the A donors let p also see b,
q also see c. Then p+q≥4. We have p≤3 since otherwise all five
see B. Again we force both b and c empty in T.

* With a T spare at b, B is a hole, p≤1 and q≥3. Hence c is
  empty in T. If p=1 then L has a T spare. Indeed, if L were
  the sixth hole after r,a,A,B,c, all q donors and their
  gateway C would have T spares, so one reaches c in T while
  two and the L packing reach c twice in D. Thus L reaches B
  in T and the other direct b offer transfers at B, solving.
* For p=0 all four see C, and C is a T hole by the same
  four-direct argument as for A, with the L packing. Apply
  the five-mark bypass of width_five.md from an A donor with
  marks A,C,B,a,c. Stop at the first exit. At a or c use the
  path in T after transferring at its source and give the
  other arrival by the three remaining direct donors in D.
  At b, if B is visited, transfer at B upon reaching it in D
  and send L to B vertically at its source and on in T. If B
  is avoided, match the path with L through B in D. In this
  latter case A or C on the path causes no conflict. For an
  occupied D exit, with no gateway mark use the D path and
  three others at A. With a mark start directly there using
  L for B or an A donor for A,C, and use three remaining A
  donors through whichever of A,C was avoided.
* With a T spare at c the L packing and two direct offers
  would already give a D pair, so q=1 and p≥3. The only
  direct c gateway must equal the packed one C, and C is
  empty in T. Also b is empty by p≥3. The sixth T hole after
  r,a,A,b,C must be B. Indeed otherwise one of the at least
  four B donors has a T spare since L differs from the
  A donors. Transfer there and reach b while three others
  reach b twice in D. Now L can use its packed c route in T
  through the far relay to C. Transfer the direct receipt at
  C in D to give the second unit there.

## Two reserves in the six-hole experiment

In either case write J for the sixth T hole after r,a,A,b,c.
Choose two reserves as specified below. Place the other three
pairs on the base with singles precisely off the T holes.
These n pebbles solve. Stop at the first pair on an exit and
use acyclic traveling-unit ancestry as in transit_cut.md.
No earlier exit occurs on any ancestry path.

If the exit is occupied in D, any ancestry path avoiding A
gives a D delivery leaving at least three donors through A.
Hence every path uses A. There can be no internal J after
A. An output at such J needs two input branches, each using
at least two leaves to get past A, exceeding the three pairs.
This count concerns traveling units, even when paths share
vertices. A pair originating at J and starting beyond A would
itself give a path avoiding A. Thus the suffix after the last
A is clear in T. Three direct receipts and the D spare at A
transfer two there and solve along that suffix.

Otherwise two arrivals are needed, so one uses only one leaf,
giving a clean path with no internal T holes. If ending at a,
transfer the first receipt on that path at the first neighbor
in D and follow in T. Three other A tokens use the intact A
spare to transfer at a. At b or c replay the base pair there
in D and transfer it. The D spares at A,J remain intact.

It remains to give a T arrival at either requested exit b,c
using the same two reserves chosen before the experiment.

1. With an A singleton X, if J is a donor site, reserve X
   and a token at J if X is elsewhere. Transfer X vertically
   and follow its packing in T. If the relay is J, transfer
   the other token there as well. If X is at J, reserve it
   and another A token, transferring X and sending the second
   via A in D back to J to transfer again, using both intact
   spares. Otherwise J is not a donor site. Reserve X and L.
   Each has routes in T to both b and c, by packing or direct
   offer. If neither route to the desired exit avoids J, send
   one unit on each up to J, then use a suffix. In this case J
   is a common far relay or a common gateway. At a common
   gateway the packed prefixes could share the same relay.
   If they do, the two units and its spare there only give one
   output. This exceptional choice can be detected before the
   experiment. Both X and L would be singletons with a common
   relay to the third exit c, say, and J its gateway. Here L
   sees B to b and X has a packed route via S to this same B,
   as shown above. Instead reserve any two A donors. Send two
   units to A, one vertically at its source and on to A and one
   directly with the D spare at A for a transfer. Every possible
   start of a clean path can be reached from A in T with no
   further internal holes. For L use the walk A,X,S,B,L,
   avoiding J. For any A donor use adjacency. Concatenate with
   the clean path and erase loops. If the source used vertically
   occurs on the resulting path, just follow its suffix from
   that source in T instead.
2. If the sole singleton is L at B, reserve it together with a
   donor at J if J is a different donor site. This handles both
   exits using L and supplementing any packed relay at J as in
   the first case. If J is L itself then p cannot be zero,
   since q=4 would force the hole at C instead. Reserve one
   A donor seeing b and another seeing c, possible since p,q
   are positive with sum at least four. Both routes are clear.
   Otherwise J is not a donor site. Reserve L and any A donor
   unless J lies on its packed b or c route. If J=B reserve an
   A donor seeing b, possible again by the q=4 case. If J lies
   on the c route reserve one seeing c. That donor supplies a
   clear route or, at a shared gateway J, a second direct input
   there. The two packed routes have disjoint interiors.

In both cases when J is a common gateway with a direct
offer among the reserves, send that offer in D and use the
intact D spare at J to transfer there. This leaves T spares
intact on the other prefix even when the direct donor is the
other relay. When both offers are packed through different
relays they start at singletons seeing different gateways from
J, so neither singleton can be the other's relay. When J is
a common far relay the prefixes are single edges from distinct
sources. Thus the supplemental inputs do not claim the same
spare.

The proof is informal. four_almost.py checks the direct
incidences, remaining hole budgets and local transfers.
