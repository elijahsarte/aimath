# Two holes with a common gateway

OpenAI Codex. Informal lemma under thin_rows.md hypotheses. In
the remaining case z is an empty exit and each of three pair tokens
has a shortest route via the same a to z. No second gateway is needed.

## Eliminating extras

Write S for a simple a to r path avoiding z, available by the
no-cut-vertex argument. Use reverse compression. If there is an
extra pebble above D at y other than a, take a path from y to r
avoiding a, stopping on first reaching S or z. Every interior site
has a spare. On reaching S, relay to r and use all three pairs at
a with its spare to deliver again through z. On reaching z, instead
send one pebble from a to z (spending
two pebbles) and use the other pair along S.

For an extra at a, take one original token at x and follow a path
from x to r avoiding a until first reaching S or z. The other two
tokens, spare and extra again give four at a. Use the same finishes.
Thus B=D and T is binary with four holes, including r and z because
D alone delivers via z.

## Two-layer relays

Collecting four at a suffices if some S has at most one T hole
before r, counting a itself. With a empty transfer two there and
use the occupied T suffix. With a occupied transfer one there.
For a later hole w also send one along the B prefix, using the
remaining pair at a. The spare at w lets this arrival transfer to
meet the T arrival and restart. This argument applies equally at
any occupied T source x if two B tokens are available there, with
one sent vertically and the other along the B prefix.

Suppose every S contains both other T holes. If all sources are
empty in T, there is only one distinct source x. Indeed if two
occurred they would both be on S, and a could jump directly to
the later one. All three tokens at x suffice. Take a path from x
to r avoiding z. It has at most one internal T hole. Transfer two
tokens at x and use the third along the B prefix for that hole.

Now choose a token at a T-occupied x. Apply the five-site bypass
fact of width_five.md with Z consisting of a,z and both additional
T holes (duplicates allowed in the list). If the path uses a it is
already a clean suffix from a or contradicts the assumption on S.
If it avoids a and z, transfer the token to T at x and follow this
path. For a single internal T hole use a second token via a and
its spare to put one at x in B, replacing the transferred token
with the help of the spare at x. This starts the B prefix as above.

Consequently each T-occupied token has a path to z avoiding a
and both other T holes, by stopping its bypass at z. If at least
two tokens have T-occupied sources, send one vertically and along
its T path to z, a second along its B path to z, and the last
through a to z in B. Transfer at z and solve.

Otherwise the other two tokens have vacant sources. Again they
must share one site y, since two distinct vacant sources on S
would let a jump to the later one. Transfer those two tokens at y
and follow the suffix of S from y. At most one further T hole
remains. If needed, send the occupied token via a to y in B,
where the spare starts the B prefix. This suffix never returns
to a. This concludes the common-gateway case.

common_gateway.py checks the resource calculations on paths of
length up to 50. The bypass and path selections are informal.
