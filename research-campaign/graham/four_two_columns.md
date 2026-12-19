# Singleton donors in exactly two columns at four holes

OpenAI Codex. In the setting of four_triangle.md, suppose
the direct profile is A,A,A,B,B, all singletons. No gateway
to the third empty exit c is offered directly. The packed
alternatives can use arbitrary gateways. As usual exclude
price six and two deliveries.

## All holes except the exits are column blockers

The triple at A gives price seven, forcing T binary with
six holes. The root r and a,b,c are holes. Indeed the five
offers to each exit, even if all horizontal, give at least
three gateway receipts by rounding up at every relay, then
at least two arrivals in D. Offers sharing a relay may all
use one of its outgoing edges to a gateway for that exit.

Each A donor over a T spare forces A itself empty in T.
Otherwise it transfers vertically and reaches a while two
other A and the B offers give a pair at a in D. Likewise a B
donor over a T spare forces B empty, using one other direct
and three horizontal offers. Thus the two remaining T holes
are precisely one per column. Each is the gateway or the
common source of every donor in the column.

## Keep both B tokens in reserve

Place the three A pairs on the base graph with singles off
r,a,b,c,A and the B blocker. In particular we always remove
the spare at A even if it exists in T. If the A blocker
is a source X, then all pairs start at X. Acyclic traveling
ancestry as in transit_cut.md cannot revisit X on a path
after leaving it. Consequently all internal vertices on a
path avoiding the two base blockers A and the B blocker,
up to the first exit, have T spares.

The mass is n. Consider the ancestry at the first pair on
an exit. If the exit is occupied in D, take a suffix from
the last of A and the B blocker on a path to it. At a B
source blocker transfer two original pairs vertically. At A
transfer twice with three direct receipts and the D spare.
At B do the same with two direct receipts and one A offer
through a far relay. Follow the suffix using its T spares.
When neither blocker occurs transfer two A tokens vertically
at the common source if it is a T hole. Otherwise transfer
one at the chosen A source and follow the path in T.

At an empty exit the base pair has one arrival along a path
from an A donor with no internal base holes. Its first
neighbor W is far because A was blocked and the donor sees
no other gateway. For a or b transfer one receipt at W in
D with the spare and follow the path in T. At either chosen
exit the four remaining tokens include two direct and two
horizontal offers. The latter still supply at least one
gateway receipt, since even two inputs at the depleted
relay W give an output. Both direct receipts use no transit
spares. Thus at least three gateway receipts give a D pair
at the desired exit to transfer.

At c simply replay the base pair in D and transfer it.
The B donors have a packed route to c avoiding all internal
T holes. Indeed its far relay sees a gateway to c, so it
cannot be any of the singleton donors. Its c gateway is
neither A nor B. If the B blocker is B, transfer one token
vertically at its source and follow this route. Otherwise
transfer both at their common source and do the same.

This completes the informal proof. four_two_columns.py checks
all column blocker allocations and the receipt counts. Together
with four_universal.md, four_almost.md and four_triangle.md
this covers every singleton-only h=4 profile with a triple
in a direct column, under the stated prism hypotheses.
