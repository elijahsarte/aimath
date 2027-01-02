# Three disjoint paths via both prism layers

OpenAI Codex. Informal prism theorem, strengthening disjoint_prices.md.
Let p=n suffice on a graph of order n. At a root r of eccentricity
at most three, assume every vertex at distance three has three
internally vertex-disjoint shortest paths to r. Then 2n pebbles
suffice for the corresponding prism target. The condition allows
three completely separate gateways with only one exit each.

Write T for the target layer and B for the opposite layer. Assume
failure. As in the proof of prism_two_test, the forward compression
T+floor(B/2) has mass below n. Therefore ceil(B/2) has mass at
least n+1. Take any subconfiguration a of this last configuration
of mass n+1, and set D=max(0,2a−1) pointwise. Thus D≤B. With h holes
D has mass n+h+2 and h+1 pairs plus one spare at each occupied site.
An occupied root suffices. Two deliveries in D solve the prism,
as does any single delivery costing at most h+2 by reserving n.

The adaptive inward bound of gateway_capacity.md has K=0, so a
single inward solution exists and costs at most eight by tracing
its binary ancestry. Thus h≥6 is done. For h≤3, a pair within two
steps costs at most four (three if h=1). A far pair has one of its
three paths occupied internally, costing four. At h=1 and both
pairs far, choose any path for the first, then one avoiding its
two interior vertices for the second. The pairs may start together.

## Four and five holes

Let b be the number of empty exits (neighbors of r), H=h−1−b.
Exclude cheap solutions. Every pair at distance two can choose
an exit. The j such pairs claim distinct empty exits or solve at
cost at most four. There are F=h+1−j far pairs. Fix three disjoint
paths per far pair, each through a gateway and then an exit.

If b<3 at least (3−b)F paths end via occupied exits. Their gateways
must be empty, or four suffice. No two can have the same gateway,
or two pairs make a packet there for four and an exit spare solves
for five. But (3−b)F>H. Consequently b≥3.

Each far pair has at least 3−H paths with occupied gateways. Those
paths must lead to unclaimed empty exits or solve for at most five.
At h=5 each such exit can occur at most twice among these paths.
Indeed two distinct occupied gateways give a solution for six, and
three pairs at one occupied gateway give four there for seven.
Each path incidence at a fixed exit uses a distinct pair. But
(3−H)F>2(b−j) when b=3 or 4, excluding h=5.

At h=4 we must have b=3,H=0,j=0. All five pairs access all three
exits. Two distinct gateways at any exit solve for six. Thus the
same three gateways work for all five pairs, one per exit, and are
distinct by path disjointness.

## Opposite-layer exception

Three pairs plus a gateway spare solve once at cost seven. This
misses the single-layer budget by one. However B has at least n+6
pebbles. If it has more, or if T has any pair to send to B, the
reverse compression has at least n+7 and solves twice. Otherwise
T has only singles and at most six holes. This last inference in
the needed generality is formalized as prism_helpers.

Among the root, the three exits and their three gateways at least
one site is occupied in T. If it is the root we are done. Otherwise
use the gateway on that path. Send all five B pairs there, combining
with its spare to obtain six. Cross vertically to obtain three at
that gateway in T. A spare there makes four, enough for distance
two. A spare at the exit instead needs only two at the gateway.
This contradiction finishes the exceptional case.

three_paths.py checks all 25 scalar cases for h=4,5, all 3125
gateway patterns for a single exit up to five labels, and all 63
nonempty target-layer interior supports. No claim of a formal
verification of the entire graph proof.
