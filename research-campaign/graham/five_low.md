# At most one empty exit at five holes

OpenAI Codex. Informal completion of the small exit counts
in the prism model of five_isolated.md. There are six
labeled pair tokens in D and four holes besides r. Exclude
a delivery for seven or less and two deliveries at any
cost in D.

An exit token solves. Each token at a gateway needs an
empty exit. Each far token seeing an occupied gateway must
reach an empty exit via that gateway. For any one such exit
at most two tokens can make these offers, by the capacities
of five_two_empty.md. A vacant gateway leading to an occupied
exit can see at most one token, since two direct receipts
there use four pebbles and the exit spare completes the
delivery for five. Consequently if no exit is empty there
are at most four tokens, impossible.

Suppose only a is empty. At least four tokens are far and
see only vacant gateways. Among the three non-exit holes
at least one is a gateway Z leading to a, since otherwise
the capacity of the gateways to occupied exits is at most
three. Use two_gateway_prism.md if no far token has a
single gateway. Otherwise take the three internally disjoint
packed paths for such a token and truncate at first exits.
At least two paths have distinct occupied exits and must
meet non-exit holes before those exits, since an unblocked
path solves for at most five. Neither can use Z. Indeed
the direct path leads through the unique gateway, and the
two other paths each start with a horizontal step and then
descend at every step, so any use of Z requires exit a.

Thus the remaining holes U,V are on distinct packed paths
to occupied exits and neither can be another gateway to a.
At most two donors can see a gateway to an occupied exit,
leaving at least two tokens seeing only Z. Fix two of them.
The packed alternatives of **each** must hit U and V in
some order. If one hole is far, send both tokens there,
then use its packed suffix through an occupied gateway and
occupied exit, a delivery for six. So both are gateways
to distinct occupied exits. A direct offer to either now
combines with a packed offer from a Z-only donor for six.
Thus no token sees U or V.

At least four tokens see only Z. Any near or live offer at
a can combine with two direct Z receipts for at most seven.
Hence all six are Z-only. The packed alternatives through U
must have a common far relay W. Indeed distinct relays give
two receipts at U from two tokens for six, plus the spare
at its exit. Likewise the alternatives through V have a
common relay S. Fix one packing per token, so W and S are
distinct by disjointness. Send three tokens to W and three
to S, adding their D spares for four at each. Each relay
sends twice to its gateway. The two gateway outputs use
the two distinct exit spares for two deliveries at r.
This contradiction proves the claim.

The exact finite test five_low.py checks the two capacity
reductions, hole types and the split of the six offers.
It does not certify the full graph argument.
