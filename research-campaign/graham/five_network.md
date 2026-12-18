# Six donors on four gateways

OpenAI Codex. Informal routing lemma with exact Python verification.
At h=5 suppose the nonroot holes are four exits. Six far tokens
each have a unique gateway, among four distinct gateways assigned
to those exits. Their counts are 2,2,1,1. Suppose each donor can
reach two other gateways of the four via distinct far intermediates.
Then there are two deliveries.

For example these routes are forced if each gateway has just its
assigned exit and the donor has three disjoint short paths including
its direct path, in the absence of a solution for seven. Truncate
paths on reaching an exit. The two others start horizontally and
descend via distinct occupied gateways to distinct other vacant
exits. A different gateway than the one assigned to an exit gives
price seven with a direct token from that exit's group. An
intermediate spare is separate from every token even when located
at the same source.

## Searching the quotient graphs

Use six labeled sources and two relay labels per source. Each far
label has an edge to its indicated gateway. Join each donor to its
two relay labels by undirected edges. The only possible physical
coincidences are among the 18 far labels. In a quotient each class
containing a source may only indicate its unique direct gateway.
A source and its two relays must be pairwise different.

For each choice of two gateways seek integral flow six. Each
token is injected separately after the transit arc of its source.
Each far vertex allows one transit through its spare. Gateway
capacities are three each. An integral flow supplies three units
to each gateway, which with its spare can supply two to the exit.
The paths can be followed by dispatching all original pairs first
and then spending the spares in path order. Flow cycles can be
deleted. Separate injections at one source need no spare.

Start with distinct labels. Given a successful flow, any further
identification preserving distinctness among the used transit
sites preserves the routing. Indeed projecting the walks retains
all their spares, and repeated vertices on one walk can be
removed. A failure must therefore merge some pair of used transit
sites. Recurse once per such pair, discarding forbidden equalities
and memoizing partitions. Each merge decreases the class count.
This covers all identifications, without assuming that witnesses
obtained for different partitions route to the same two exits.

Exact five_network.py checks 324 route patterns up to permutation
of the two donors in each double group. The search visited 4,854
partition states without a failure. Merely assigning distinct
intermediate labels to the two or more nondirect donors misses
valid solutions. The network permits switching between donor
neighborhoods, including through spare pebbles at donor sites.
No graph or enumeration theorem has been promoted to Lean.
