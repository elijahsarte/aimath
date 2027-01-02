# Two holes with one-sided path choices

OpenAI Codex. Informal extension of two_routes.md at p=n. Assume
eccentricity at most three. The test D has one spare per occupied
vertex and h+1 labeled pairs. At h=1 two deliveries always exist.
At h=2 two deliveries exist if every far pair has at least two
available exits, or if every far pair has at least three gateways.
The two alternatives apply to the whole configuration.

First, n sufficient implies connectivity and no cut vertex. If v
separates x and r, zero v,r and put three at x and one elsewhere.
There is only one pair and it dies on reaching v. Thus any site
has a path to the root avoiding any specified other nonroot site.
For h=1 feed two pairs into an integral flow with unit capacity
on occupied transit vertices, injecting after this constraint at
the two sources. As in twin_bypass.md no cut of capacity one is
possible. The resulting occupied paths deliver twice.

For h=2 let z be the other empty site. A pair at distance one or
two suffices at cost at most four, leaving n, as does any shortest
path avoiding z from a far pair. Assume then that all three pairs
are far and every shortest path from each uses z.

If z is a gateway, all three pairs are adjacent to it. Consider the
network with all three pairs injected as above but assign capacity
one also at z. No cut of capacity one is possible. Integral flow
gives two paths from distinct pair tokens. If one uses z, omit its
prefix through z and send its pair and the unused third pair directly
to z. The resulting two pebbles start the suffix. This proves the
first alternative since z cannot be an exit when every row has
at least two exits.

If z is an exit and every row has three gateways, take any occupied
path avoiding z from one of the sources. If it meets a gateway in
the union of the three rows, truncate at the last such gateway and
feed it from a row offering that gateway. Otherwise use the original
source. At most one gateway spare in the union is used, so the two
other pairs can each choose a different unused gateway. They send
two to z for a second delivery. The case of z being a gateway was
already settled.

The remaining obstruction under no width condition has z as the
unique exit for all three pairs. If all rows have at least two
gateways, failure forces a repeated two-element row by the last
gateway argument. More precisely, for any truncation whose gateway
is g, the two remaining rows must become the same singleton on
deleting g. Thus they coincide before deletion and both contain g.
thin_rows.py checks the row implication on up to five gateways.
