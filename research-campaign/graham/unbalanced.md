# Removing the balance requirement

OpenAI Codex. Informal strengthening of mixed_paths.md. For p=n and
a root of eccentricity at most three, it suffices that every far
source either has three internally disjoint shortest paths (type A)
or has four distinct gateways on shortest paths reaching at least two
distinct exits collectively (type B). Indeed assign each gateway to
one exit, using at least two exits. Three distinct assigned exits give
type A, so assume type B has exactly two assigned exits, possibly
split three versus one.

Use the notation and initial reductions of mixed_paths.md. At h=1
if a type B row occurs, pick a heavy exit of that row (at least two
gateway choices). Route the other pair via another exit, then use
a different gateway at the heavy exit. At h=2 two disjoint paths
suffice. At h≥6 use the same adaptive bound. For h=3,4,5 and b<2,
every far pair needs at least one empty gateway to an occupied exit,
distinct across pairs or cost five suffices. But F=h+1−j>H=h−1−b.

At h=4 we have b=2 or 3. Every type B row has at least three occupied
gateway choices, hence a heavy live exit. If type A is present, it
has all b exits live (three paths and at most 3−b missing gateways).
It shares the heavy exit and we solve for six. If all rows are type
B, their F heavy exits cannot be distinct among b−j unclaimed exits.
The all-A case is covered by the four-hole argument in three_paths.md.

At h=5 each live exit accepts at most two pair offers without solving
for seven. For b=2 each row has a live exit, and for b=4 each has at
least two. Either count exceeds the total capacity 2(b−j). For b=3
we have H=1 and each row has a live exit. Since F=6−j, the only
possible equality has j=0 and each row offering just one exit.
Then all rows are B with at least three occupied gateway choices
at that exit. A second row offering the same exit solves for six.

## The three-hole obstruction

Here b=2 and H=0, and all four pairs are far, of type B. We need
four different gateways with even color counts as in mixed_paths.md.
A gateway adjacent to both exits resolves parity immediately. With
globally colored gateways suppose two rows can pick distinct red
gateways. Complete greedily to get at least two red. If the same
is possible for blue, the alternating-component argument gives
exactly two of each. Otherwise one color, say blue, is confined
to a single gateway across all rows, since every row offers both.
The red triples admit distinct representatives unless all identical.
Indeed every proper subfamily satisfies Hall's condition, so the
only failure is union size three. Thus the sole residual pattern
has a common triple of red gateways and a single common blue one.

In this pattern the opposite layer B has a packet of price six via
two red gateways. Since D has mass n+5, failure forces B=D and
at most five holes in the binary target layer T by the reverse
compression argument of three_paths.md. Consider the seven sites
consisting of the root, the two exits and the four gateways.
At least two are occupied in T. If the root is occupied we are done.
Two B pairs through distinct red gateways with their spares send two
to the B red exit, hence one vertically to the T red exit. If this
meets a spare we are done. If any red gateway has a T spare, reserve
that gateway when picking the other two. A third B pair through it
combines with the B spare to send one vertically to that gateway,
producing a second pebble at the T red exit. Otherwise both the blue
gateway and blue exit have T spares. One B pair via the blue gateway
and a vertical move suffice. This proves the criterion.

unbalanced.py checks all 120 target supports with at least two
occupied sites among seven, and 122,082 four-row multisets with
four to seven globally colored gateways up to exchanging colors.
Exactly 87 multisets fail the parity step, all of the specified form.
The graph theorem has no full Lean certification.
