# Removing two-exit packings in the three-hole test

OpenAI Codex. Informal lemma in the setting of prism_three_free.md.
For h=3 we need the short path packing only at original far donors
with a unique gateway having just one exit. A gateway with two
exits now needs no packing.

Use the D test of three_paths.md. Failure excludes a delivery
costing at most five, and excludes two deliveries. There are
four tokens (pairs) and a spare at each D site other than the
root r and two further holes. A singleton with three packed
paths would have an entirely occupied route, so there is none.
If all tokens are near or have at least two gateways, use
two_exit_width.md. Thus some token is at a far site with its
only gateway G seeing at least two exits.

If G is vacant then at least one exit d of G is occupied.
At most one token sees G. If no exit is empty every direct
gateway is vacant and can see only one token. This is impossible
even with two vacancies. Thus there is one empty exit a.
The other three tokens cannot be near, as in prism_four_free.md.
They all see at least two occupied gateways leading only to a.
Use the three-hole argument of prism_three_free.md when G has
at least three exits. For exactly two exits the following detail
needs checking. If G and its source both have T spares, each
occupied D exit of G is a T hole by vertical transfer. If one
exit of G is a, transfer at the source and reach a via G in T,
using two other pairs at different gateways for the D match at a.
Otherwise both exits of G are T holes. This last possibility is
considered separately below.

## Occupied flexible gateway

Both remaining holes must now be exits a,b. There can be no
near token since G can match its claim for five. Each far token
offers either a gateway to both exits (retain just this gateway)
or at least two gateways with one exit each (retain two). Retain
the original G. All these gateways are occupied. If the four
choices have distinct representatives they can each send onward
using the D spare there. At least one is flexible, so choose its
exit last to make both arrival counts even. This gives two
deliveries.

Except when all rows are confined to G, two tokens can make a
delivery for six via G and a different gateway. Reverse compression
therefore forces T binary with five holes. Every exit receiving
two D arrivals must be a T hole by vertical transfer. A gateway
is also forced if one token can transfer there with its spare
and the others can still put two on one of its exits in D without
that spare. Otherwise the T spare at the gateway gives a second
arrival at that exit in T.

Run python3 -B prism_double_three.py. Renumber the flexible
gateways by decreasing multiplicity, order the remaining gateways
by exit, exchange exit names to favor a and sort the rows.
The exact enumeration covers 277 lists including possible
relabelings. Of these 250 have four distinct representatives,
and 20 force too many T holes. The remaining seven are as follows.

* In two lists three gateways and a are forced. In one list
  two gateways and both exits are forced. A token exists whose
  removal leaves all the forced gateways represented and two
  arrivals available at each forced exit. The code checks the
  last token in the first case and the first token in the second.
  Use the width_five.md bypass from this source marking the four
  nonroot T holes. Transfer at the source and follow the T path.
  At its sole hole send the second unit vertically from the
  remaining tokens, using a gateway spare or two exit arrivals.
* In three lists there are two flexible G tokens and two others.
  The two others either share their entire row (one flexible
  gateway or a split pair), or use disjoint pairs, one pair for
  each exit. Both exits are T holes. See below.
* One list uses only G.

## Two G tokens

Take a bypass from the first G source marking G and all nonroot
T holes except the source itself. Stop at the first exit.
If this is a or b the prefix avoids G. Follow the D prefix to
its first offered gateway if present, otherwise to the final
predecessor of the exit. This site has a T spare, since the
marked exit was the sole mark. Transfer there and send to an
offered exit (to the path exit at an unlisted predecessor).
The remaining three tokens can send two to that exit without
the spent spare. This is checked for each offered gateway.
No other offered spare was used in D.

If the exit is occupied in D and the path uses G, the exit
has a T spare. Follow the D path to the exit and transfer
there. Otherwise the path avoids G. For shared rows deliver
directly along it. The remaining G token uses its spare and
the last two tokens send together through one gateway even
without its spare. For disjoint rows, if any offered gateway
occurs, start the suffix from the last one using its direct
token. The other disjoint row still has both spares available
and G can match it. With no such gateway, follow the D path
and retain the same direct match.

## All four through G

Here the packet costs seven, so the reverse compression can
exceed D by at most one unit. In particular T has at most six
holes. Indeed the combined number of excess B units and T pairs
is at most one and the support size of T is its mass less the
number of pairs. Both exits are T holes since three direct
tokens via G put two on either exit.

Choose any source x. At least one of x,G is a T hole, since
otherwise transfer at x and send to G in T. The other three
tokens and G spare transfer two more vertically at G, giving
four there. Hence marking G and all nonroot T holes other than
x costs at most five marks. Take a bypass from x. If it meets
G, transfer two units at G as above and follow the occupied
T suffix. If it meets a or b as first exit, use the D prefix
and transfer at its predecessor as in the preceding case.
This predecessor is not G. The other three tokens via G
supply the matching pair at the exit. Otherwise follow the
occupied D path for one delivery and use the remaining three
via G for the second.

## Completing the vacant case

Continue the argument of prism_four_free.md. When at least one
of G and its source P is a T hole, its proof uses just one
occupied exit of G. In the remaining case both exits d,e of G
are occupied in D and vacant in T. Besides r,a,d,e only one T
hole remains. If an ordinary donor has a T spare, transfer at
that donor. Each of its two or more occupied gateways would
need a T hole, since two other ordinary tokens through distinct
gateways put two at a in D. Thus all three ordinary donors are
at the same T hole x.

Choose two of their gateways A,B and take a bypass from x
marking a,A,B,G. If G occurs before the first exit, follow the
D prefix to G, combine with P and send via d. Two other tokens
then solve via A,B at a. If the first exit is a, transfer at its
predecessor with the D spare. That gateway has a T spare and
is not A or B, so combine the T arrival at a with a pair sent
in D via A,B. At any other exit outside d,e follow the D path
and transfer there, using its T spare. At d or e transfer at
the predecessor instead. It is a gateway different from G
and occupied in T. Transfer also at P and continue via G in
T to the same exit. The two routes use distinct T spares.
This finishes the proof. The finite enumeration checks only
the occupied gateway reduction. The bypass argument and the
graph lemma remain informal.
