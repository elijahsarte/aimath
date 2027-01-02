# One separator suffices for the vacant far site

OpenAI Codex. Informal theorem. In five_hub.md remove the
additional assumption about incoming alternatives. Keep three
internally disjoint short paths including a shortest path at each
single-gateway far site, one exit per gateway, eccentricity at
most three and base sufficiency.

Use the same price-seven reduction to three groups of two
donors. Fix the two packed alternatives for each donor. They
go through distinct far sites and distinct gateways. Any alternative
through an occupied far site ends at another group's designated
gateway. At least one per donor does so.

## Find a site t and prove every donor touches z

Use the absorbing two-target networks of five_hub.md for all
three target pairs. If any has value six we are done. Otherwise
for each pair take a cut of capacity below six. The cut options
are exactly four injections and one transit, or two injections
and one terminal. In fact two terminals cost six. Each remaining
terminal requires deletion of its two direct injections. Without
a terminal deletion both donors of the third group have paths
to targets, so removing injections alone would require all six.

If all cuts are of the first kind use the common relay proof
of five_hub.md. The cuts themselves suffice for that proof.
Take t to be the common relay. Every donor touches z, and after
deleting t from the occupied subgraph the three groups lie in
separate components.

Otherwise suppose the cut removes the terminal of group A and
the two injections of B. Set t=g_A. In the occupied graph minus
t neither an A nor a C donor reaches g_B. Otherwise a shortest
such path is a surviving flow path, since the only other absorbing
target was t. In particular B is separated from both other groups.
No A or C donor can have an occupied alternative to B. A B donor
cannot have an occupied alternative to C either, since reversing
that path from g_C and using the direct edges gives access from
a C donor to g_B avoiding t. Thus each donor has at most one
possible occupied alternative gateway, so its other packed path
must pass through z. This proves the common adjacency in this
case too.

## All first-exit paths are forced

Mark all donor sources, all three designated gateways, all the
chosen occupied intermediates, and z. Consider any simple path
from a donor to its first exit. Suppose this exit is occupied or
it is e_j and the path avoids g_j. Keep the suffix beginning at
its last mark.

If this mark is occupied, a token of some group i can start the
suffix. At a source spend its own pair. At a gateway send a
direct token there and use the spare. At a relay send a token
there from a donor witnessing the relay and use its spare.
Take the source option whenever applicable. Supplement the
arrival at an empty exit with a direct token of j, through g_j.
This is possible even if i=j since the gateway g_j was avoided.
Choose k different from i and j, ignoring j for an occupied exit.
Both k tokens remain, as do at least two tokens outside k. Send
the latter to z, then via the spare at a k source to g_k. This
combines with the two direct receipts and the gateway spare.
The suffix uses none of those spares.

If z was the last mark, choose an occupied alternative from a
group i donor to group k with k different from j, again ignoring
j at an occupied exit. Such a transfer exists, for example from
group j itself. Reserve that donor and the two k donors to
deliver through g_k. Reserve one j token if necessary to reach
the first exit directly. At least two tokens remain to reach z
and start the suffix. Every transit spare used elsewhere is
marked and hence off the suffix. All initial pairs can leave
before the transit moves.

## Three separate pairs on the base

Therefore the first exit on any such path is empty and its
assigned gateway occurs on the path. Put singles except at the
root, three exits, z and t. Add one pair from each group. Base
sufficiency gives a solution at mass n. Truncate at the first
exit pair. Use the two-output argument of five_hub.md: the
gateway needs its initial spare and three separate paths of
receipts, with no earlier joins. Those paths avoid t and z.
In the common relay case this contradicts separation. In the
second case the A gateway has no spare. The B gateway cannot
receive an A or C pair, and the C gateway cannot receive a B
pair by the same separation. This finishes the contradiction.

Exact five_separator.py checks the cut options, 44 suffix budgets
and six ordered separator cases. The graph argument is informal.
