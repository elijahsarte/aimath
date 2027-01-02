# Three-exit separators and a four-connected prism theorem

OpenAI Codex. Informal theorem. Let n suffice on G and let r have
eccentricity at most three. Suppose every distance-three site has
at least two internally disjoint shortest paths to r. If deleting
any three neighbors of r still leaves every far site connected to r,
then 2n suffices at this prism target. In particular the prism bound
holds for four-connected class-zero graphs of diameter three with
two internally disjoint shortest paths per distance-three pair.

In fact a failure requires three exits whose deletion disconnects
**every far pair source in the test** from r. It suffices to assume
the stated deletion condition only for sources of width (2,2).
Here is the reduction, with the width qualification explained below.

Use the odd test D of three_paths.md and allow both layers when
necessary. With the root empty there are h+1 pairs and h holes.
A packet of price h+2 suffices. For h≥6 use the adaptive bound
of gateway_capacity.md since no far site has a unique shortest path.
For h=2 some shortest path has occupied interior. For h=1 any pair
not far solves for at most three. Two far pairs can take disjoint
interiors even at width (2,2). Indeed if every edge of the second
incidence graph meets both edges of a matching in the first, the
second uses the same two gateways, with only the crossed edges.
But a gateway's available exits are independent of the source.
Thus the two graphs coincide, and the matching itself suffices.

Apply three_holes.md and twin_bypass.md for h=3,5 and h=4 with two
empty exits. Fewer than two empty exits at h=4 are impossible in a
failure, by the distinct vacant gateway count of path_width.md.
Only h=4 with b=3 empty exits remains. At least one far row must
have width (2,2) by width_five.md, which only used the width condition
on the rows present in the configuration.

## Reassigning a pair to the last gateway

Suppose any far source has a path to r avoiding all three empty exits.
As before j near pairs claim distinct exits and no far row can reach
a claimed or occupied exit, since every gateway is occupied. Hence
m=3−j is two or three, and F=m+2 far pairs remain. For each choose
a matching of size two among its gateway and exit choices. No two
rows may choose different gateways for the same exit, or six suffice.
Consequently all chosen edges use at most m gateways. Each row uses
two distinct gateways. Each gateway has some fixed exit to which it
can send, regardless of the chosen row.

If the path avoids these gateways, use one pair along it. Among
the remaining m+1 rows, some gateway occurs at least three times,
since 2(m+1)>2m. The three pairs and that gateway's spare make
four there, sufficient to solve again.

Otherwise let a be the last chosen gateway on the path. Use only
the suffix starting at a and feed it a pair from a row using a.
We may choose which such row. If m=2 any choice leaves three
rows using the other gateway. For m=3 there are ten incidences
in five rows. At least five are outside a, so some other gateway
b occurs at least three times. If it occurs four or more times
any choice works. Otherwise if every row containing a contains b,
then a occurs at most three times, so the third gateway occurs
at least four times and we use it instead. In the remaining case
choose a row using a but not b. This leaves a triple at b.

The suffix beyond a is occupied internally and avoids all other
chosen gateways. Relaying the pair consumes only the spares there,
even if a different pair source lies on the suffix. Additivity
allows the second delivery from the triple. The proof also works
when the newly selected source itself occurs on the suffix, since
its spare was separate from the pair. This gives the contradiction.

last_gateway.py exhausts the row and gateway selections for m=2,3
and the seven two-gateway incidence patterns with both exits.
The routing arguments remain informal.
