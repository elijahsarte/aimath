# Relay cuts for two occupied gateways

OpenAI Codex. Continue the vacant Z case. With at least two Z-only
donors, any other token supplying c through an occupied gateway
solves for seven together with two Z receipts. Claims at a and b
are excluded by a Z-only donor's packed alternatives. With exactly
three Z-only donors the three others therefore use A,B, both
represented since capacity is two per column. Another gateway on
either exit would combine with a direct offer for seven. The live
assignments up to symmetry are A,B,B and A,B,AB. We allow extra
edges to Z and ignore them.

Here is a general exact test for the one-relay strategy. For k
donors let N(S) be the union of relay neighbors of a subset S.
Each relay can forward to A, B or both. Write U and V for the
sets forwarding to A and B. Require p arrivals at A and q at B
with p+q=k. Distinct transits exist exactly when for every S

    |N(S)| ≥ |S|,
    |N(S) ∩ U| ≥ |S|−q,
    |N(S) ∩ V| ≥ |S|−p.

Indeed inject one per donor, split each relay with unit capacity,
give the two gateways sink capacities p,q and use unlimited arcs
elsewhere. Fix source-side donors S and source-side gateways G.
An optimal cut pays k−|S| on injections and the capacities of G,
plus one per neighbor in N(S) with any output outside G. Every
such split must be cut, and all remaining neighbors can keep both
halves on the source side. The four choices of G give the three
tests and a tautology. Integral max flow proves sufficiency.

For three Z-only donors retain just their packed relay pairs.
Every nonempty subset sees both outputs and at least two relays.
Thus for A,B,B the only obstructions are at most two relays in
total or a unique relay to A. For A,B,AB we choose which direct
output to use for AB. Three distinct relays in the union suffice
since one output then has at least two relays. Spend original
pairs before transits as in five_network.md.

Exact five_three.py enumerates 87 partitions of the six roles
with distinct relays per donor. 75 allow either split, four only
each particular split and four neither. These are obstructions
only to this restricted strategy. The general flow proof and
graph reduction are informal.

For four Z-only donors with one direct assignment each to A and
B, we need two receipts per gateway. Each triple must see three
distinct relays, the full set at least four, and each output at
least two. All smaller tests follow from each packed pair alone.
The replay finds 1,411 successful and 246 obstructed partitions.
