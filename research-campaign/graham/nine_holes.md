# Two horizontal alternatives at nine holes

OpenAI Codex. Informal extension of growth_sum.md. In its odd
test with h=9, under the same two-alternative assumption at
unique far sources, there is a delivery costing at most eleven
or a pair of deliveries. This suffices for the prism reduction.

Assume both outcomes fail. Use the generation and counting of
branch_growth.md with exactly two specified routes per active
donor. Put K=E+N. Each active exit is empty. Appending one donor
costs at most nine if the test solves (only one transfer).
Two active donors are separated as before, since the earlier
augmented emitter and the cross transfer cost at most 7+4.
If three active sources touch a far vacancy and one source is
exceptional, relay the other two through that vacancy and the
exceptional source to its emitter for at most 5+6. Thus at most
two routes are lost per vacancy unless all its touching sources
are appended. In that case N≥3 is necessary for excess loss,
and 1+E+N+H≤9 with E≥H+2 gives H=1 and N≤4. Even then the
excess loss over 2H is at most two.

The multi-exit frozen emitter tests still cost at most ten.
The active branch tests still cost at most eleven. In particular
a reserve and a transfer giving a multi-exit output cost six,
and an original output costs at most four, or five when restoring
the parent after diverting the local donor. Thus only inactive
branches may require the full price twelve. Without such branches
the final contradiction survives even the two additional lost
routes because the count has slack four.

## Costly branches

Keep a fixed matching and label assignment as in branch_growth.md.
Call an inactive branch costly if any augmented assignment gives
a delivery. Necessarily each of the four units in such a delivery
is a horizontal transfer of cost three, possibly reserved. The
exit must be empty and it cannot have any prior emission (direct
or frozen), since one could combine that output with another
for at most ten. Each contributing gateway is empty after all
direct receipts, since otherwise its existing unit can replace
one of the transfers. Thus the four transfers are at one empty
gateway or split equally between two.

In fact **every** offered gateway of a costly branch is empty
after direct receipts. Otherwise redirect a donor to the nonempty
choice, using a new donor if needed. The four-transfer packet
loses at most one unit, retaining at least one output. The new
output costs at most five. Redirection is valid because matched
reserves and unmatched donors are distinct, and each representative
has a disjoint set of available intermediates.

Let b count costly branches, and z count their empty single-exit
gateways after receipts plus the distinct offered empty multi-exit
gateways assigned there. Each branch has at least one such gateway.
An empty exit without prior emission has d≥2+2z' where z' counts
empty single-exit gateways. Each included empty multi-exit gateway
is paid from Z. Thus, writing D' and Z' for the remaining ordinary
deficit and empty multi-exit count,

    D' + 2Z' + 2S + 2H + 4 + 2(z+b) ≤ 2E,
    1 + E + N + H + z + b ≤ 9.

Hence z+b≤3, K≤6. When H≥1 also N≤2, so the excess vacancy
loss cannot occur. There is only one costly branch.

If z=1, this branch receives at most K points since the gateway
is unique. Charge the matched donor of that gateway, if any,
only one more point: the K bound includes its route to the
gateway, so only its other route may be uncounted. Thus

    2K ≤ K+1 + 2Z' + 2H + S + D' + 2N.

Together the bounds imply K+1≥8, impossible.

## Equality and two deliveries

At z=2 we must have E=5, N=H=0. The root, six empty exits and
two empty gateways exhaust all nine holes. No costly gateway
can have several exits. Another exit would either be occupied
or exceptional. Its output alone would solve with a spare or
with the exceptional emitter, since at most one of its two
donors comes from that exceptional branch. All other deficits
and multi-exit savings vanish. Thus the only possible offers
are to those two gateways, since no other branch can accept
even a point. Every representative offers both.

Here the five exceptional exits each have J=0 by equality in
the global charge. Each emitter is occupied and receives exactly
two local pairs. These ten pairs are the entire stock of pairs.
The choice between the two at each emitter was arbitrary. More
directly, substitute either for the representative and repeat
the argument: no new branch can be appended since the only other
empty exit has positive deficit. The only possible costly branch
is still that exit, and its two gateways are the only empty ones.
Consequently each of the ten donors offers both gateways via
distinct intermediates. Across different exits the intermediates
are disjoint by separation applied to any two representatives.
Within one exit use different intermediates for the two pairs,
possible even when their sources coincide. Send all ten transfers.
Any split a+b=10 gives at least four outputs to the same exit,
and hence two deliveries. This finishes the contradiction.

NineHoles.lean verifies the numerical bounds and delivery count.
nine_holes.py checks nine feasible costly-branch budgets, three
redirections and 16,807 products of local equality patterns.
The graph argument is informal.
