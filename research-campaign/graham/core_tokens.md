# Three neighbors suffice with no upper bound on the clique size

OpenAI Codex. Informal proof, strengthening core_prices.md.

Let K be a clique of size at least three in a graph of order n.
If every vertex outside K has at least three neighbors in K, then
the graph and its Boolean prism have pebbling numbers n and 2n.
Extra edges outside K are unrestricted.

## The resource count

Split every stack into labeled pairs and at most one spare pebble.
Write P for the total number of pairs and I for the total number of
vertices without a spare, counting empty sites. Assume the root is
empty and no pair can solve directly. Give each pair a row of three
distinct clique sites where it can deliver one pebble, allowing its
own site. The same row may occur multiple times. A row meeting a
spare makes a packet of two pebbles there for cost three. Two rows
meeting each other make such a packet for cost four. Thus if no packet
is possible, all rows are disjoint and avoid all spares. In particular
they occupy 3P sites without spares. Costs count just the input pebbles.
Resources in different packets may use the same vertices provided the
input pebbles are disjoint, by additivity of pebbling production.

Suppose P≥2 and I≤2P. There is a packet. If the root belongs to K,
the packet solves for cost at most four. Otherwise fix three neighbors
of the root in K as exits. A packet can put one pebble at any chosen
exit, or solve outright if formed there. If an exit has a spare, use
that exit and solve for cost at most five, including the case where
the packet itself uses that spare and solves directly.

Suppose then that all three exits lack spares. If some row meets an
exit, use that pair to put one pebble there. The remaining P−1 rows
either supply a packet or are disjoint and avoid spares. In the latter
case they use 3(P−1) sites out of at most 2P−1, since the root is
outside K. This forces P=2, and the last row then contains all three
exits. Thus the second delivery always exists at total cost at most six.

If no row meets an exit, at most 2P−4 sites accessible to the rows
lack spares. Prefer a packet using a spare if one exists. After such
a packet, failure to form another would imply 3(P−1)≤2P−3 since
just one spare was consumed. Otherwise take a two-row packet.
Then P≥3 since for P=2 every accessible site has a spare. Failure
to form another would give 3(P−2)≤2P−4, again impossible. Send
both packets to the same exit. This proves the price bound eight.

## Application

At mass n one has I=2P. If P=0 the root is occupied. If P=1,
at most two sites are empty, one the root if unsolved. Deleting
the other empty site leaves a connected graph, so the pair moves
along an occupied path to solve. Thus the resource count proves the
order-mass assertion.

Use prism_two_test in FiberRemainders.lean with p=n. For a test
with h holes the mass is n+h+2, P=h+1 and I=h. An occupied root
can reserve one and solve again from the remainder. For h≥6 the
price eight leaves n. For h=3,4,5 the required price is h+2.
A clique root or an exit with a spare costs at most five. Otherwise
h≥4 and any row meeting an exit gives cost at most six. If none
does, there are at most h−4≤1 accessible sites lacking spares.
Two different pairs may therefore use distinct spares for cost six.
In each case the unused mass solves again.

For h=1,2 use exactly the small-hole path construction of
core_prices.md, deleting at most one nonroot hole. Every outside
vertex left has at least two surviving clique neighbors, as required.
The one-pebble-per-nonroot configuration supplies both lower bounds.

## Finite controls

Run python3 -B research-campaign/graham/core_tokens.py. With six clique
sites and three exits it checks multisets of triples and spare sets
up to permutations within exits and their complement. The two through
five pair counts give 2,100, 23,100, 141,680 and 680,064 tests.
These finite tests check disjoint packet costs. The general graph
argument is informal and uses the previously Lean-checked prism test.
