# Lifting the two outputs of the three-pair test

OpenAI Codex. Continue four_barrier.md. We need a pair in T at
the reached exit. Each base suffix can carry one unit given
two at its starting blocker, since its internal sites are
occupied in T. Neither suffix can meet an internal site of a
packed prefix from X to its blocker: the prefix to the meeting
point and the suffix thereafter would avoid all blockers.
The same observation works for any prefix avoiding blockers
internally. Thus we may substitute such prefixes.

## Distinct blockers

For I and J together give each two T units by the original
live transfer and one X token via its relay as in four_barrier.md.
The relays are distinct. Neither R nor S can be the other
blocker, and using a source spare is compatible with the
original token there.

For J and Z give J the same two units at cost one X token
and M. If Z has a T spare send two more X tokens there in D
and transfer. If Z is empty in T, do this and also transfer
the fourth X token at X, using its T spare to reach Z.
Both suffixes can now run, even when they end at the same exit.

## Both outputs from J

If J=B there are three internally disjoint prefixes from X
to B. None is direct since X sees only Z among gateways.
Transfer one X token at the first internal site of each
prefix, using its D spare. Follow the three paths in T to
B. M via B with the B spare supplies the fourth T unit.
The D spares are disjoint since none of the first internal
sites is B. Use both suffixes in T.

If J=S=M the edge X,J could be repeated. Put two on J in T
by transferring the M token and one X receipt with the D
spare at J. Use one suffix to reach the exit in T. In D send
three other X tokens directly to J. A fourth receipt comes
from L via A,R,X,J. When I=R=L shorten this to L,X,J.
Otherwise I=A and R is the only additional transit before X
besides the blocker A. No D suffix can meet R in that case
since X,R and the remaining suffix would give a clean path.
Neither suffix meets X by acyclicity or A when I=A by the
loss count. If L=R shorten the walk by deleting its loop.
Consequently these four D receipts can run both suffixes
using all needed spares. Transfer at the exit, giving the
second T arrival there. This handles arbitrary multiplicity
of the direct edge.

The graph proof is informal. four_barrier.py and FourBarrier.lean
check the scalar losses and lifting budgets only. No claim
about four Z-only tokens with both live donors restricted to
one column is made here.
