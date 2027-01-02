# Assign each gateway one of its exits

OpenAI Codex. Informal improvement of common_anchor.md. Under
the same root, sufficiency and five-path hypotheses, label each
gateway by **any** adjacent exit. Use the chosen labels instead
of requiring a sole exit in the lists of live_relays.md and
common_anchor.md. The sources under consideration must still
have genuinely unique shortest paths. Thus flexibility means a
different gateway labeled by the own exit, or two gateways with
the same label. If any two nonflexible sources with different
own exits are within two far steps or share a label on their
lists, the prism bound holds. It suffices to find one labeling.

## What remains after freezing

Use the original adaptive test with all exits retained through
the selection of the W tokens. Ignore the labels until this point.
As in live_relays.md remove every donor touching a far vacancy,
then select one survivor from each represented own exit. There
are N such representatives with 2N≥T+4. Their listed horizontal
transfers cost three and use disjoint intermediate spares.

For a gateway with multiple exits let s be its initial stock, t
its receipts in the frozen test, C=ceil(s/2)+t, u=floor((s+t)/2).
Write Z and P for the counts still empty after freezing, labeled
by nonexceptional and exceptional exits respectively. If D is
the sum of original doubled nonexceptional deficits then

    D + 2Z + 2P ≤ T.

Indeed a frozen emitter contributes at most two above its unit
allowance, offset by at least two blocked exits. A nonemitter
contributes at most its allowance, saving one if still empty.
This keeps the previously unused savings in the same charge.

## Exceptional labels

A proposal to an exceptional label solves as in return_relay.md
if the destination gateway has a unit after receipts. A multi-exit
gateway cannot already emit there because exceptional exits are
unblocked. A single-exit nonemitter already has a unit by equality.
If the gateway is still empty, two representatives offering it
suffice. Their own exits are different, so at most one token is
diverted from this branch. Its emitter retains at least two units.
Use the two transfers for six plus at most four for the other
output. If the emitter starts occupied save one, otherwise fold
its vacancy on the paths from the external representative, giving
h≥5+E+1. This pays the cost in either case. Consequently at most
P representatives have exceptional proposals. Discard them.

## Restoring a labeled gateway to a branch

For each nonexceptional exit include all its labeled multi-exit
gateways in the branch, keeping their frozen receipts. An included
emitter previously blocking that exit is now counted internally,
so decrease its blocked indicator by one. The adjusted doubled
deficit changes by 2(1+u−C) per included gateway. Since positive
initial stocks are odd, this is at most zero unless the gateway
is still empty, when it is two. Thus original d plus twice the
number of still-empty multi-exit gateways included at this exit
is a nonnegative upper bound on its adjusted deficit. These upper
bounds sum to D+2Z. A frozen emitter labeled elsewhere still
blocks all its other exits in their separate tests.

Run the anchor selection on the surviving representatives. The
number Q assigned satisfies N≤Q+P+1. Hence 2Q>D+2Z and some
branch beats its upper bound. Use the same extra anchor or
redirection argument with adjusted counts. If the adjusted
deficit is negative the inequality is only stronger.

## Price with several exits

The uniform prices of live_relays.md need just one refinement.
For a delivery using a gateway whose initial stock was zero,
every exit of that gateway must be empty: otherwise combine its
output (cost at most six) with an exit spare. If none of its exits
is exceptional, ignore the gateway as well as the other E−1
exceptional exits when folding. The source has unique shortest
path so cannot be adjacent to this contributing gateway of the
nonexceptional branch. Any short path visiting it has to pass
afterward through one of its empty, nonignored exits.

If a contributing gateway also has an exceptional exit, it is
a multi-exit gateway. Its two units come entirely from initial
stock, frozen receipts and selected transfers. In particular it
does not compete for shared receipts of the exceptional test.
Send its output to that exceptional exit. At most one selected
transfer originates in that exceptional branch. Its original
emitter therefore retains two units. This costs at most six
plus four, saving one if that emitter starts occupied. Otherwise
fold the emitter vacancy on the five paths from any other
exceptional source as above. This settles the case.

Consequently when a delivery uses a gateway initially empty,
one can assume h≥5+E+1. When neither contributing gateway was
initially empty, use the occupied-gateway estimates even if
unrelated gateways are empty. A direct emission costs at most
three and another output at most six. Without a prior emission
one can retain at least one initial unit, giving cost at most
ten, and the adjusted deficit is at least two. For an initially
empty contributing gateway, the earlier bounds ten, eleven,
twelve apply respectively with a prior emission, without one
but all gateways nonempty after receipts, or with a remaining
vacancy and no prior emission. They fit by LiveRelays.price
using the upper bound on the adjusted deficit.

MobileGateway.lean proves the local charge and aggregate counting
steps with warnings fatal. The odd-stock assumption matters:
stock two with no receipts would violate the adjustment estimate.
Exact mobile_gateway.py checks 41,942 small delivery assignments.
The graph argument is informal.
