# Using base sufficiency at the same separator

OpenAI Codex. Informal structural reduction continuing last_gateway.md.
Let the three empty exits separate the far sources from r, and put
one pebble on every site except those exits and r. Add two pairs
at **any** far source x, even one holding only one pair in the
original configuration. This artificial position has mass n, so
it solves. In fact it supplies two internally disjoint paths from
x to the same exit, with all internal vertices outside the three
exits and r.

To prove this, until a pair occurs at an exit, each move consumes a
pair and creates at most one pair. An arrival at an empty site
consumes one permanently. Crossing the separator needs a pair there,
so the first two arrivals at the separator must go to the same exit.
Indeed the first arrival loses one pair. If the second loses another
there can be no moves left. Before these two arrivals no other move
can lose a pair. If there are not two internally disjoint paths from x to the first
exit e where a pair occurs, Menger gives a single separating internal
vertex v after deleting the other two exits and r. The first arrival
at v can combine with its spare to emit once. A second arrival alone
does not permit a second emission. For the precise obstruction, count pairs on the x side with weight one, individual pebbles at v
with weight one and pairs elsewhere with weight two, including
individual pebbles at e with weight two. Initially three units,
required four. Moves across the cut obey the weight rule of
HoleWeights.bound. Thus the desired paths exist.

## Consequence for the balanced pattern

Choose a matching of size two for each of the five far pairs (j=0).
Assume the selected gateways are distinct across the three exits and
have multiplicities 4,3,3. Choose x supporting a row containing the
gateway of multiplicity four. If both paths above encounter selected
gateways, truncate at their last such gateways. These are distinct.
Feed each by one original pair, retaining three pairs to solve via
the remaining gateway. Such an assignment always exists, checked by
gate_suffix.py. The two suffixes require only the gateway spares
and their disjoint interior spares. They deliver once together.
If one path avoids the gateways entirely, feed it the pair at x.
Among the four other pairs one can reach its exit via the selected
gateway and the remaining three can use another gateway. This is
also checked by gate_suffix.py. Thus this pattern cannot fail.

## Other assignment types

The multiplicity patterns of five rows choosing two of three sites
are 550, 541, 532, 442 and 433 in descending order. In 442 there
are three rows avoiding the low site, since exactly two use it.
balanced_exit.py verifies all 21 multisets. gate_suffix.py checks
63 unordered suffix choices. If the complementary site has at least
three offers and both suffixes have a supplier then a reserve triple
is always possible. For 541, 532 and 442, exit_choice.py exhibits a
row for which deleting it still allows a direct allocation after
any gateway-free bypass. Thus applying the artificial test at that
row forces the two last gateways to be the two most frequent ones.
The vertical_exit.py diagnostic tabulates necessary conditions on
target-layer spares by combining direct assignments at each gateway.
