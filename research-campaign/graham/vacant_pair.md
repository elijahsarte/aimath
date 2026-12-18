# Closing the common vacant gateway case

OpenAI Codex. Informal conclusion of live_matching.md. For three
holes with exactly one vacant exit, two gateways per far token
suffice, irrespective of their vacancy. We have four far tokens
each adjacent to a,w, where w is empty and a has a spare in D.
Both lead to the empty exit z. The other hole is r.

## Reverse extras

Choose a path from a to r avoiding z and truncate at the last
of a,w. This gives a suffix S starting at g in {a,w} with no
internal holes. Any extra pebble in reverse compression can reach
a,w,z or S using only spares up to the first hit. If it reaches
S after g it can continue to r, and three tokens through a suffice
again. For an extra reaching a or w, distribute the four tokens
to have four at a and two at w (including the spare and extra).
Use one pair at g for S and send two pebbles to z with the rest.
For an extra at z, send two tokens to w and one to a. Use one
pair for S and the other for z. No suffix spends a spare used by
the initial relay. Thus B=D and T binary with five holes, including
r and z because three tokens through a can deliver via z.

## Bypass

If some token has an occupied T source x, both a and w must be
vacant in T. Otherwise transfer at x and follow the occupied
gateway to z in T. The other three tokens through a send two
to z in B. So transfer at x and use the five-site bypass with
the nonroot T holes. With only a or w as a path hole, send two
remaining tokens to that gateway to transfer there. With only
z use three through a. With only the fifth hole use another token
via a to x, then the B spare at x starts along the same prefix,
avoiding w and z. Transfer at the hole to restart in T.

Otherwise at most three sites host all four tokens. Choose x with
two and transfer those two to T. Apply the bypass from x with
Z the nonroot T holes other than x together with a,w. This has
size at most five. A sole a or w hole again uses the two remaining
tokens. At any other sole T hole except z, start one remaining token
along the B prefix, using a relay through a to x if that token
is elsewhere. The B spare at the hole permits transfer. At z
we may redesign the allocation before transferring anything.
When at least three tokens start at x, use two for the T prefix,
one for the B prefix and one via a for the second B arrival at z.

When exactly two tokens start at x, at least two distinct sources
are vacant in T. Therefore a or w is occupied in T. Use one token
from x along the B prefix to z. If a is occupied in T, one token
to a with its B spare transfers there and sends one to z in T.
The remaining two tokens through w give the second B arrival at z.
If w is occupied in T, use two tokens to transfer there and one
via a to z in B. Transfer at z finishes in both cases. The bypass
prefix in this case avoids both gateways, since z was its sole
site of Z.

vacant_pair.py checks the allocations including the different
starting multiplicities. The path choices remain informal.
