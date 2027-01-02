# A single extra step at a congested exit

OpenAI Codex. Informal extension of two_gateway_prism.md. Keep
n sufficient and root eccentricity at most three. A far site
is at distance three, a gateway at distance two and an exit at
distance one from r. A branch consists of the gateways whose
only exit is a given e. Use the following two hypotheses.

1. Every far site with only one gateway has five internally
   disjoint paths of length at most four to r.
2. For each far x with a unique shortest path x,g,e,r there
   is a chosen path x,y,g',e,r with y far and g' different
   from g in the same branch. The sets of chosen y sites for
   different exits are disjoint. Reuse within one exit is allowed.

Then 2n suffices at the prism target. In particular the large-hole
argument can allow arbitrarily many unique shortest paths at
different exits. If the unique paths occur at at most one exit,
hypothesis 2 is unnecessary.

## Short tests

Use D as in three_paths.md. The one- and two-hole cases are
unconditional by thin_rows.md, common_gateway.md and two_holes.md.
For three to five holes, if any token has just one gateway, its
five paths include one with no internal vacancy. Relay using its
spares for cost at most five, leaving n. Otherwise the small-hole
proof of two_gateway_prism.md applies to the tokens present.
Those arguments only use two gateways at sources of far tokens.

## Long tests

Let h≥6. Exclude every solution costing h+2 or less. In particular
there is no inward delivery, whose binary ancestry costs at most
eight. We refine the adaptive accounting in gateway_capacity.md.
Let H count vacant far sites. Freeze the routing of all far tokens
with a multi-exit gateway to such gateways. Of the other tokens,
call those with access to several branches shared and all others
local. Test each branch by sending every available local and
shared token there, choosing any eligible gateway for each.

For a branch with m gateways define R as the sum of the initial
gateway ceilings, incoming token count and initial exit stock.
Write J for the number of incoming shared tokens. In a blocked
branch (the exit already receives a frozen output) R≤m. In an
unblocked branch R≤m+2. Indeed at most one gateway emits and
then the exit is empty. Each nonemitter contributes at most one.
The emitter contributes at most three. Equality R=m+2 requires
that emitter to have stock three after receiving at least two
tokens, with every other gateway at stock one. Call an unblocked
branch exceptional when equality holds and J≤1.

The sum over far sites of initial ceilings is their number minus
H plus the number of outgoing tokens, since D has only odd
positive stocks. Count the frozen tokens at their chosen gateway.
Every emitting multi-exit gateway contributes at most two beyond
its unit allowance, offset by at least two distinct blocked branches.
Count local tokens in full and shared tokens at half weight per
available branch, covering each shared token at least once. Thus
R−J/2 is the relevant charge. Except at exceptional branches this
is at most m+1, with at least one unit saved per blocked branch.
At exceptional branches allow one extra. Summing gives
n+1 ≤ n−1−H + number of exceptional branches.
Here the target is empty. Hence at least H+2 branches are exceptional.

Each has a local token at its emitter. If that token can move to
another gateway in the branch, redirect it there, giving stock
two at both and solving inward. Thus the token has a unique
shortest path. This already proves the at-most-one-exit variant.
By hypothesis 2 at least two exceptional branches have an occupied
chosen y. For each such branch redirect the local token via y,
using its separate spare even if tokens at y are also routed.
We get two emissions into the exit. The four units at the two
gateways cost at most nine in total. More precisely, each initial
spare costs one, each directly incoming token costs two, and the
one detour adds one. The cost is at most eight unless both
gateways started empty. In this last case the branch accounts for
three distinct holes including e. If h=6, two such branches
would require six nonroot holes. Thus one rerouting costs at
most eight. If h≥7 either rerouting suffices.

This contradicts failure and proves the stated conditional graph
result. detour_capacity.py exhausts the two-gateway stock cases
and checks the branch arithmetic on finite ranges. DetourCapacity.lean
checks the scalar bounds. The adaptive graph routing remains informal.
