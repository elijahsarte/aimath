# Two exceptional exits at six holes

OpenAI Codex. Informal continuation of six_shared.md. Let L be
the number of initially empty exceptional emitters and k the number
of empty ordinary exits. At E=2 we have H=Z=S=0 and all ordinary
deficits and shared charges vanish. Exceptional emitters get two
local receipts if occupied and three if empty, all with unique
shortest routes. The three holes outside the root and exceptional
exits include L+k specified sites.

A transfer to an occupied ordinary exit solves since all its
gateways have a unit. At an exceptional exit only an initially
empty emitter or an initially vacant nonemitter paired with an
initially empty emitter can survive. Indeed a transfer to an
occupied emitter makes four for eight, and a nonemitter supplies
an output for four if occupied or five if vacant, alongside the
old output for three or four. This includes own returns.

An empty ordinary exit with all single-exit gateways occupied,
once offered via an occupied gateway, is forced to have one
ordinary emitter with a spare and a single local receipt by
six_holes.md. Its donor has a unique shortest route and cannot
offer its own exit through an occupied different gateway. Use the
parent transfer and divert its pair, or if the intermediate is
the same redirect the parent instead, as in six_shared.md.

## L=0

Each exceptional donor offers two ordinary empty exits. If k=2
there is one gateway vacancy. Choose one of these exits with all
single-exit gateways occupied. Even a transfer via a vacant
multi-exit gateway fails to avoid the forced-emitter conclusion.
A frozen nonemitter would combine with the prior output for
five plus at most three (unless a different frozen emitter started
empty, but there is just one vacancy). A frozen emitter starting
empty has stock three, which would need three frozen pairs.
Only three pairs remain outside the exceptional branches. In that
case both exits are blocked, the frozen emitter is the only
vacant gateway and each donor must offer it on both routes,
since an occupied gateway combines with a block for eight.
Distinct gateways forbid this. Thus we obtain an ordinary local
donor. It cannot return via a vacant multi-exit gateway either.
That gateway has a unit, and at another of its exits either an
exit spare or an output for three is available, independent of
this local donor. Only one alternative remains, impossible.

For k=3 all gateways are occupied. Both offered branches acquire
local donors. Their two alternatives must reach the two other
ordinary empty exits, forcing the third branch as well.

## L=1

Donors at the empty emitter cannot reach their own exit except
via an initially vacant nonemitter. They need at least one
ordinary empty exit. If k=1, the sole other vacant gateway must
serve the return. It cannot have another exit. Indeed its unit
with the transfer gives an output for five, and a different
exit has an exit spare or output for three. A frozen emitter
there cannot block the exceptional branch. The ordinary exit
therefore has all its gateways occupied and its new donor
cannot return. Only the empty emitter's exit is left to it.

Thus k=2. Both ordinary exits acquire local donors. Every chosen
alternative goes to one of those ordinary emitters or to the
empty exceptional emitter, excluding the donor's own branch.

## Saturated routing

For (L,k)=(0,3) the seven direct tokens form groups 2,2,1,1,1.
For (1,2) they form groups 3,2,1,1. Each group represents an
emitter. In six_dense.py a row lists two distinct allowed
destinations via two distinct far intermediates. Take unordered
rows within the exceptional groups and exchange the two groups
only when both have size two. Singleton rows are forced.
Restricted growth strings on the intermediate positions enumerate
all possible coincidences. Stop a prefix as soon as it routes
two deliveries independent of all unused alternatives.

Choose two target groups and keep all their direct pairs. Each
exceptional target needs one more receipt, each ordinary target
two. From donors outside the targets match distinct pairs and
distinct intermediate spares to these needs. At a shared
intermediate use any witnessed outgoing gateway. One may also
reach an exceptional emitter via the spare of its donor who
witnessed that intermediate. This last move needs a spare check.
No intermediary can be an occupied-emitter exceptional donor
source since no route offers that gateway. An empty-emitter
donor source can only be an intermediate offering the empty
emitter. It cannot also be adjacent to an occupied-emitter
exceptional source, since sending its pair via that source
would cost eight. Thus if using a cross transfer into the
empty emitter its donor-source spare cannot be consumed by the
other target. Cross transfers use distinct target groups.
Original pairs may always leave before the spare moves.

Exact Python passed at prefix lengths 4 through 7 with counts
27,465, 119,508, 41,929, 2,391 for (0,3) and
9,574, 4,176, 40,014, 92,606 for (1,2).
The graph reduction is informal. L=2 remains separate.
