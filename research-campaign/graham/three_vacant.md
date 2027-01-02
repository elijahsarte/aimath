# Three vacant-only donors force a small separator

OpenAI Codex. Informal reduction under the assumptions of
five_split.md and four_same.md. Suppose three of the six donors
see only the empty gateway Z leading to c. Exclude price seven.
The packed alternatives at a and b of each such donor exclude
near and double claims there. At c two direct Z offers exclude
a live offer there. In the following take the remaining three
donors far with live offers. The occupied choices are forced
to a single gateway per active exit as in five_split.md. Each
gateway has capacity two direct donors under price exclusion.
Hence both are active. After exchanging a and b if necessary
assign two direct to A and one to B. Every packed alternative
from the three Z-only donors uses A or B.

Consider the undirected graph of far sites. Allow paths from
each of the three Z-only sources to a site adjacent to A or B.
Only vertices after the starting site consume capacity, one per
far vertex, including the last. A path can traverse another
source using its spare independently of its injected token.
One path to A and two to B suffice, giving three inputs at
each live gateway. Thus failure implies one of the following.

* A single far vertex separates all three sources from B.
* Two far vertices separate all three sources from both A and B.

Here deletion removes transit capacity only. Sources can still
start a path from a deleted vertex. To prove this, split each
far site into input and output with capacity one, join outputs
to neighboring inputs with capacity four and add the terminal
gateway edges from outputs with capacity four. Inject the three
tokens at outputs by separate unit edges. Use terminal capacities
one at A and two at B. By integral max flow, failure yields a
cut of capacity at most two. If only one or two injections are
retained on the source side, at least one cut unit is already
spent, and a retained source has two disjoint packed paths to
distinct terminals. Blocking them costs at least two more.
With no retained source the cost is already three. Hence all
are retained. Cutting the B terminal edge alone cannot suffice,
and cutting A leaves at most one transit deletion to block B.
Otherwise at most two transit deletions block both.

The one-site obstruction requires every packed B relay to be
the same site. In the two-site obstruction all packed pairs are
the same unordered pair. This holds simultaneously across every
choice of packed routes. If the live assignment can be reversed
and the two-site obstruction fails, both a common A relay and a
common B relay would be forced, contradicting that failure.
This leaves only the two-site obstruction in that case.

The finite check three_vacant.py tests the exact one-step
criterion on all partitions of the six packed relay labels.
It does not check the general graph proof.

## Strengthening when the single B separator is essential

Use all six injections in the same network, increasing both
terminal capacities to three. A failure still gives a cut, now
of cost at most five. Let U be the injections whose starting
outputs remain reachable after deleting the cut edges (discard
redundant cut edges). Write k for their count. The transit
and terminal portion has cost strictly below k. Both terminals
cannot be reachable. If neither is reachable only Z-only tokens
can be in U, and the two packed alternatives force k=3 and the
two-site obstruction. If only A is reachable, U excludes the
B donor. Thus k≤5. At least one Z-only token is retained, so
one transit deletion is necessary to block B, forcing k=5.
If only B is reachable at most four injections remain, and
again a Z-only token forces a transit deletion, impossible.

Consequently unless the two-site obstruction holds, a single
far vertex separates **all five** Z-only or A injections from
B. In particular no A donor has a B offer, and every packed B
relay from any singleton A donor is also the common vertex.
Conversely either stated obstruction blocks this six-unit
network by the displayed cut. This converse concerns the flow
model only, since pebbling can reuse a depleted transit at
additional cost.
