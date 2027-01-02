# Concentrated sources with two live columns

OpenAI Codex. Informal completion of four_spread.md after
four_common.md. Use four Z-only pairs at X, one pair at L
seeing A and one at M seeing B. Neither L nor M sees Z.
Fix packed alternatives X,R,A,a and X,S,B,b with R≠S.
Exactly one of X,Z has a T spare. As before, L can reach B
directly or by a horizontal offer, and M likewise reaches A.

## The two other holes block packed routes

After one X token transfers at an occupied far neighbor W
using its D spare, the three other X tokens plus L,M still
put two on a in D. Send L directly. If M goes directly as
well, three at R give at least one receipt even if depleted.
Otherwise four horizontal offers including M give at least
two receipts, since only one relay may lack a spare. The same
holds at b. At c use three X and one reverse live route
through A,R or B,S to X and then Z. Choose the relay different
from W. Every original pair is independent of its source spare.

Thus both packed alternatives have a T hole before their exit:
otherwise transfer at the first relay and follow the route in
T. The two residual holes I,J are in {R,A} and {S,B}
respectively. By the direct-route test of four_common.md,
I=R implies I=L, and J=S implies J=M.

Every path from X to a first exit hits I,J or Z. Otherwise
the first neighbor is far (X sees only Z among gateways).
Transfer there and walk in T, supplementing the exit from D
as above if necessary. Nor can a path end at an occupied exit.
Take the suffix from its last blocker. At Z send four X tokens
there and transfer twice. At I use L vertically if I=L or via
A and its spare if I=A. A second T unit comes from one X
token transferred at R, continuing to A if needed. When R=I=L,
the original pair and the extra unit with its spare transfer
separately. When I=A the suffix cannot hit R since a clean path
from X would result. The same holds at J. Thus two units at
the last blocker can always follow the suffix in T to solve.

## Leave J occupied in the base test

On the base graph put holes at r,a,b,c,I,Z, singles elsewhere
and add three pairs at X. These n pebbles solve. Stop at the
first pair on an exit and take an acyclic ancestry. By the
preceding reachability restrictions this exit needs two arrivals.
All paths start at X and pass a blocker. Total loss, the sum
of inputs minus outputs over internal sites, is at most one.
Each internal site loses at least zero since it starts with
at most a spare. Empty blockers lose at least their number of
outputs, J loses at least its outputs minus one. Together the
blockers must send at least two units, by tracing both arrivals
back to their last blocker and using nonincrease along unblocked
segments. Hence exactly two outputs occur, at least one from
J. Every other internal site outside the blockers has exactly
one input and output if used. Neither output can enter another
blocker, since both must reach the exit. Prefixes and suffixes
have disjoint internal sites. Direct edges may be used repeatedly.

Either J has three inputs and two outputs or J and one empty
blocker each have one output. In the latter case J has one
input and the empty blocker two. See four_lift.md for the
transfer of these alternatives to the prism.
