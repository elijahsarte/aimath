# Two disjoint bypasses with two interior choices

OpenAI Codex. Informal continuation of three_holes.md with n sufficient,
eccentricity at most three and k,d≥2. This settles every five-hole
configuration, and the four-hole case with two empty exits. In
particular only h=4,b=3 remains in this approach.

## Two bypasses

Suppose all far rows can use the same two distinct gateways a,b
assigned to distinct empty exits e,f. The root is empty and every
other site apart from these five has a spare in D. Choose two far
pairs. They have paths ending at the first site of {e,f,r}, avoiding
a,b, with disjoint interiors. The paths may end at the same site.
To see this, delete a,b and use a vertex-capacity network with two
source tokens of capacity one attached at the pair sites, possibly
the same site. Each ordinary vertex has capacity one for *transit*
using its spare. Inject the tokens after this capacity edge, since
neither needs the spare at its own source. Ordinary arcs and final
sink connections have capacity two. No cut of capacity one exists.
Indeed deleting one source token leaves a route by the bypass fact
in width_five.md with Z={a,b,e,f}. Removing one transit edge still
allows a path by adding that site to Z (omit it if it is the chosen
source). Stop the path at the first exit or the root. Integral flow
and cycle deletion give the claim. Sending both pairs therefore
spends no spares at the four specified sites.

## Five holes

Keep the notation from width_five.md. For b≥3 that proof still works.
In particular when b=3 each row has at least one live offer, so in
the equality case each uses the sole vacant gateway for a second
exit. For b=2 the rows without live offers must use both vacant
gateways. There are at least two such rows since F−1>2(2−j).
Neither vacant gateway leads to an occupied exit, since two pairs
could meet there. Both empty exits are reachable from this pair
of gateways, so two nonlive rows can put one at either requested
exit. Any claim or live offer now solves for at most seven.
Thus all six rows use the common vacant gateways and reach both
exits. Apply two bypasses. If one reaches the root, four other
pairs via one gateway solve again. If both reach one exit, this
already gives one delivery, and four pairs suffice again. If the
bypasses reach different exits, two pairs at each gateway suffice.

## Four holes with b=2

Let z be the unique vacant nonexit besides r. Each far row has a
live offer. A near claim would force all remaining rows to reach
that claimed exit through z or to reach an occupied exit through z.
Indeed they need a second distinct exit besides the unclaimed one.
Two pairs via z then combine with a claim or an occupied exit.
Thus j=0. If z leads to an occupied exit, at most one row uses z.
Among the other four each uses at least two occupied gateways and
offers both exits. The price-six exclusion forces a common single
occupied gateway at each exit.

Select one occupied gateway for each exit having live offers, fixed
across all rows offering that exit. This is possible because two
different rows using different gateways at one exit would solve for
six. Choose a two-edge matching for each row. If its matching uses z
leading to an occupied exit, treat that row as exceptional and route
it by the single bypass below. There can be only one exceptional row
and every other matching then avoids z. In all other cases the chosen
matchings have forms AB, AZ or ZB. A and B are occupied gateways for
e and f respectively and Z is the vacant gateway in the other position.
If A and B coincide, all rows use that common gateway and z. Both
can reach both exits when both orientations occur. Use a fixed
orientation throughout.

When all rows use the two occupied gateways, or one exceptional row
has been set aside, choose a bypass from the exceptional row (any row
if none) avoiding A,B,z and ending at the first of e,f,r. This uses
the five-site bypass fact. Four regular rows remain. Three through
one occupied gateway put two at its exit and the fourth can match
the bypass at the other exit. If every row uses one common occupied
gateway and z, use two bypasses. Three remaining pairs suffice via
the occupied gateway for equal endpoints or a direct root delivery.
For distinct exits use one pair at the occupied gateway and two at z.

For mixed matchings with A and B distinct use a single bypass avoiding
A,B,z. one_bypass.py checks all 18 mixed multisets and chooses the
bypass row before its endpoint is known. It assigns the other four
pairs to their indicated gateways, sends floor(stock/2) to the
corresponding exits and verifies two deliveries in every case.
Contributions to z intended for different exits are paired separately,
which is legal even though z is a single site. twin_bypass.py checks
the common-gateway scalar allocations for equal or different endpoints.

three_exits.py records why one naive extension fails at b=3. With
one common occupied gateway for each of three exits, a bypass may
consume the spare at the unprotected gateway and end at its exit.
Counting only the four remaining direct pairs is insufficient on
all 21 row multisets. This is a failure of a restricted routing test.
No formal Lean verification of this argument.
