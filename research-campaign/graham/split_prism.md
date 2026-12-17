# Boolean prisms of all connected split graphs

OpenAI Codex. Informal theorem using the Lean-checked prism_two_test.
For every finite connected split graph G, π(G □ K₂) ≤ 2π(G).

Write K for the clique, S for the independent part, n for the order,
p=π(G)=n+g. Orders one and two follow from radius_two_prism. Take
n≥3. If g=0 every vertex has degree at least two. Indeed at a leaf
root put zero there and at its neighbor, three at any other site and
one everywhere else. The only pair can travel but dies at the empty
neighbor, giving a failure at n.

## A necessary degree inequality

For x,r in S with disjoint neighborhoods A and B, respectively,

    |A| + |B| + g ≥ 6.

Put seven at x, zero at A, B and r, and one elsewhere. To see failure,
give x weight floor(stock/2), each A site weight stock, each B site
weight twice stock and r weight four times stock. At every other site
use twice floor(stock/2). The sum cannot increase on a move. In
particular moves from x go only to A, and only B can reach r.
The initial weight three precludes reaching four. Thus n+5−|A|−|B|
is below p. This argument only requires x,r nonadjacent with disjoint
neighborhoods, so it also applies beyond split graphs.

## Test configurations

For D=(2a−1) truncated at zero with sum a=p+1, let h be the number of
empty sites and L=h+g. There are L+1 disjoint pairs plus one spare
at each occupied site. Total mass is p+L+2. It suffices either to
deliver twice or to deliver once at cost ≤L+2, leaving p untouched.
An occupied root is immediate. Clique roots follow from radius_two_test
since they have eccentricity at most two. Take an empty root r in S,
with exits B=N(r) of size d. Then L≥1.

Pairs on exits solve directly. Every remaining pair can place one
pebble at any site in its row, the set of its clique neighbors for a
source in S and the whole clique for a source in K (keeping one at
the current vertex is allowed). A row meeting an occupied exit solves
for three. A row meeting a spare makes a two-pebble packet for three,
and intersecting rows make a packet for four. Either packet can deliver
once to any exit, or solve if already on one. There is always a packet
because otherwise the L+1 nonempty rows are disjoint subsets of at
most h−1 empty clique sites.

* For L=1 all nonroot sites are occupied. Unless solved for three,
  both pairs are outside the clique with rows avoiding B. Choose
  distinct entries and distinct exits, possible by minimum degree two.
  Route along the two occupied interiors to deliver twice.
* For L=2 there is an occupied exit. Indeed h=1 or else g=0 and d≥2.
  Each row has an occupied site by the same count. A packet for three
  plus an exit spare costs at most four.
* For L≥3 any occupied exit gives cost at most five. Hence assume all
  exits empty. If a row meets an exit, send there. For L≥4 the remaining
  L rows have a packet since L>h−1, yielding cost at most six. For
  L=3, d≤h−1≤2. Two rows hitting a common exit suffice. Otherwise at
  least two of the four rows avoid B, and either has an occupied entry
  by the count below. Use one such packet for total cost five.

It remains that all exits are empty and all rows avoid B. Each row is
from S and has at least 6−g−d sites. At most h−1−d of these are empty.
So each row has at least 7−L occupied entries. At L=3 assign the four
pairs distinct occupied entries greedily and send four pebbles to one
exit for two deliveries. At L=4,5 two distinct occupied entries give
cost six. At L≥6 form a packet. If it consumes one row and a spare,
L rows remain and at most h−d nonexit clique sites lack a spare. If it
consumes two rows, L−1 rows remain and at most h−1−d lack a spare.
Either way a second packet exists by disjointness counting. Total cost
at most eight completes the proof.

## Controls

Run python3 -B research-campaign/graham/split_prism.py. It checks
inclusion-minimal rows (adding choices preserves routability), normalizes
holes by permutations within exits and nonexits, and enumerates row
multisets, including repeated sources. With clique size six for L=1,2,3
and four for L=4,5,6 the counts are 506, 7801, 62027, 4679, 10626,
19978. The short packet test misses 3 cases at L=1 and 71 at L=3,
all verified by allocating pairs for two deliveries. These are finite
resource tests. The general proof has not been fully formalized.
