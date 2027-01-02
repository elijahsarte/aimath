# Three alternatives at seven holes

OpenAI Codex. Informal theorem under the exact path hypotheses of
eight_holes.md. At h=7 a delivery costing at most nine exists.

Assume failure and take one local token from each exceptional
emitter. On its three alternative paths each obstruction must
include a vacancy outside the root, the exceptional exits and
the initially empty exceptional emitters. Indeed a path to an
exceptional exit through an occupied intermediate can add a
unit to its emitter for at most nine. If the gateway is different
and occupied, use its spare and the emitter's two direct units
for at most eight. A different gateway of that exit cannot be
another exceptional emitter. On a path to an ordinary exit the
usual occupied relay costs five. Thus with L initially empty
exceptional emitters, 1+E+L+3≤7. There are two or three exceptional
exits and at most one initially empty exceptional emitter.
Distinct selected sources cannot share an occupied far neighbor:
land at a branch whose emitter is initially occupied for cost
4+5=9. Adjacent sources solve even more cheaply.

## Two exceptional exits

Here H=D=Z=S=0 by the slack inequality. All six proposals have
occupied intermediates. Each must reach an ordinary empty exit.
For an exceptional exit the remaining possibility of an initially
empty gateway is harmless: a nonemitter of that branch has one
unit after receipts, at price at most two. A multi-exit gateway
has a frozen unit and cannot emit into an exceptional exit.
Combine with two direct units at the emitter for price at most
nine. For an occupied ordinary exit zero deficit forces all
gateways to have one unit after receipts and the relay solves.
A frozen emitter has stock three and any transfer to it solves.

A shared ordinary exit must have at least one initially empty
gateway on the proposed paths. Otherwise both transfers arrive
via initially occupied gateways. If different they give two
outputs for eight. If identical, stock at least two before the
transfers yields four units costing at most nine. At stock one
the transfer gives one output for four, and some other output
already exists by zero deficit and the empty exit. Indeed without
one R≤m, b=0. The two transfers are compatible since donors are
external to this test. The same argument permits a multi-exit
gateway: if it emits directly it has stock three, and otherwise
it is separate from the prior output.

Each offered exit thus accounts for its vacancy and additionally
a gateway vacancy if shared. For distinct shared exits the latter
vacancies are distinct by disjointness within the first donor's
packing. This accounts for six holes besides the root and the
two exceptional exits, impossible.

## Three exceptional exits

Here L=0 and only three remaining holes are available. Each
donor uses all three, one per alternative. A far vacancy must be
on all three rows. Pick one row and send two of the three pairs
to the vacancy. Its gateway is occupied. If its exit is ordinary
it is occupied too, so relay directly. If exceptional send the
two donors external to that exit and combine with its emitter.
The cost is at most four plus one plus three, or four plus five
when landing on the emitter itself. Likewise a gateway vacancy
is common to all three rows. Send two transfers through distinct
occupied intermediates to that gateway and then to the proposed
exit. An ordinary exit is occupied. At an exceptional exit use
the two external donors and the emitter's output for total nine.

Thus the three additional holes are ordinary exits, each reached
through occupied intermediates and gateways by all three donors.
Since D≤2 at least one has zero deficit. The shared-exit argument
above works there too: a frozen emitter even of stock two now
starts occupied and two transfers make four for at most nine.
This rules out the last case.

Exact seven_holes.py checked 4,158 two-transfer assignments
through seven gateways. All 49 price exceptions used vacant
gateways on both proposals. The stronger guess of two distinct
gateway vacancies fails at one empty gateway with two direct
receipts and both transfers: the cost is ten. SevenHoles.lean
verifies the numerical cases. Graph proof informal.
