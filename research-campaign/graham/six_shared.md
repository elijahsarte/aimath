# Three exceptional exits at six holes

OpenAI Codex. Informal prism reduction with an exact finite routing
certificate. Assume the two alternatives of two_at_eight.md. At six
holes exclude price eight and two deliveries. By six_holes.md with
two paths, E≤3. We eliminate E=3.

## Force two empty ordinary exits

Every exceptional emitter starts occupied. Otherwise its own donor
needs two further holes outside the root, three exceptional exits and
its emitter. For every local exceptional emitter donor each of its
two alternatives now uses exactly one of the two remaining holes.
A vacant gateway used this way must still be empty after receipts.
Indeed its exit is occupied or exceptional, so even an output for
five suffices alongside an exit spare or an exceptional output for
three, including on returns. Each such gateway costs two in the
doubled charge, either in Z or in d at its occupied ordinary exit
(where every gateway has at most one unit and the exit has one).
Each far vacancy also costs two. Hence there is at least one ordinary
empty exit. If just one, all ordinary deficits vanish.

Consider an ordinary empty exit of deficit zero. Its single-exit gateways are
initially occupied, since a gateway vacancy would be the other hole
and was just shown to remain empty, with only occupied ordinary
exits or multiple exits available. More precisely a multi-exit
vacancy might also reach this exit but no selected path to this
exit uses it, since that would spend both holes. All single-exit
gateways of this branch start occupied.

Every selected donor offers this exit. The prior-output test of
six_holes.md forces the offered gateway to be an ordinary emitter
with one spare and one receipt. A prior output elsewhere combines
with the offer for at most eight, and stock three at the offered
gateway gives four for eight. This includes frozen emitters.
The receipt is local and has a unique shortest route by redirection.
Its source w also needs two holes on its alternatives. It cannot
use this exit itself. Indeed on a return via an occupied intermediate
and occupied different gateway, divert w and use the selected offer
to restore an output at the old emitter. The two outputs cost eight.
If the intermediates coincide redirect the selected offer to the
different gateway and keep w direct. A return through a vacant
gateway or intermediate uses both remaining holes, impossible
since the other path also needs one. Thus w has only one hole
available. This contradiction excludes any such zero deficit.

Both remaining holes are consequently ordinary exits A,B. Their
deficits must be one each. There is no other slack, including no
shared receipts at exceptional branches. Both A,B have prior
outputs since R+b≥m+1. The same prior-output test forces one
ordinary gateway with a spare and a direct receipt at each, and all
other gateways with only their spares. Hence J=1 at each. All six
exceptional receipts are local, with unique shortest routes.
There are only seven pairs. The last pair is shared by A,B and
can be directed to either. All selected alternatives from the six
donors reach the indicated two ordinary emitters, through distinct
far intermediates within each row.

## A finite two-delivery certificate

Group the six labeled donors into three pairs by exceptional branch.
Each donor has two intermediate labels, one for A and one for B.
Coincident labels mean the same physical site. A donor can use
either outgoing edge witnessed at an accessible label. These labels
cannot be donor sources since they see an ordinary gateway and the
sources have unique exceptional routes. The seventh pair can be
dispatched before any spare at its source is used.

The exact checker six_shared.py first retains five rows in groups
of sizes 2,2,1. Keep the omitted donor available for direct use in
the third exceptional branch. Column zero has the shared seventh
receipt. The following schedules each give two deliveries.

1. Send two transfers to column zero and three to column one.
2. Fill one exceptional emitter with its two direct receipts and
   a cross transfer. The latter uses an external donor, an
   intermediate it shares with a donor of that emitter, and the
   spare at that latter donor source. Send three remaining donors
   to one ordinary column, or just two to column zero. The checker
   conservatively asks for three even there if filling group three.
3. Fill two exceptional emitters with distinct external tokens from
   outside both groups, using different intermediate spares.

All schedules use distinct intermediate labels and disjoint pairs.
Cross transfers into different branches use different donor-source
spares. Each filled gateway has four units including its initial
spare, giving two units to its own exit.

Restricted growth strings enumerate every equality pattern on ten
intermediate positions with different labels in each row. Of 43,833
patterns, 31,025 pass schedule one, 12,440 more pass two and 332
more pass three. Of 36 failures only 12 persist after switching
the shared receipt. Extending these by a sixth row gives 252
canonical extensions. All pass after permitting group permutations,
either omission within the last group and either shared destination.
No assumption of separation between exceptional donors was needed.

SixShared.lean certifies only the numerical width and deficit splits.
The partition enumeration is exact Python. Its reduction from the
graph and the physical schedules are informal. E=2 remains separate.
