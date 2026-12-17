# Two disjoint paths when p=n+1

OpenAI Codex. Informal theorem. Let n+1 suffice on a graph of order n.
At a root of eccentricity at most three suppose every distance-three
site has two internally vertex-disjoint shortest paths to the root.
Then 2(n+1) pebbles suffice for that prism target. This fills the
one-gap case left by disjoint_prices.md.

Use the notation of three_paths.md with p=n+1 and L=h+1. Again take
D≤B of minimal odd form with ceiling mass p+1. It has L+1 pairs and
mass p+L+2. If L≥6 the adaptive inward bound gives a solution costing
at most eight since K=0. If L≤3 a pair has an occupied path costing
at most four since at most one nonroot hole is present.

## The only exceptional pattern

For L=4,5 exclude all single deliveries costing at most L+2.
As before j near pairs claim distinct empty exits among b empty
exits. F=L+1−j far pairs use two disjoint paths each, and there
are H=L−2−b nonroot nonexit holes. If b<2 we have (2−b)F>H,
impossible by the distinct vacant gateway count of three_paths.md.
At L=5 and b=2,3 each far pair has at least 2−H occupied gateway
paths to unclaimed exits. There are more than two per such exit
on average, since (2−H)F>2(b−j). This gives cost at most seven.

At L=4 we have b=2,H=0 and j=0. The five far pairs can each reach
both exits by occupied gateways, which must be identical across pairs
for each exit, else six suffice. Call the two paths from each source
x via these vertices x–a–c–r and x–b'–d–r. Write Z={a,b',c,d}.

As before D has mass p+6 and a solution costing seven. Hence failure
requires B=D and T to consist of singles of mass p−6=n−5. The root
and Z must all be empty in T, since an occupied interior vertex would
help three incoming pebbles at its gateway as in three_paths.md.
Thus T has one pebble everywhere else.

## A cut forced by the base pebbling number

Choose x supporting one of the five far pairs. There is a simple
path from x to r using at most one vertex of Z. Otherwise let q(v)
be the minimum number of vertices of Z strictly before v on a walk
from x, capped at two (two if unreachable). Deleting loops can only
lower this count, so q(r)=2. Give v weight per unit 2^q(v). At
vertices in Z and at r count individual pebbles as units. Elsewhere
count disjoint pairs as units. A move from v spends at least the
weight at its destination because q(w)≤q(v)+1[v∈Z] for a neighbor w.
The configuration T plus six at x has weight three, below the target
weight four, but mass n+1, a contradiction.

If the path avoids Z, transfer the chosen B pair to T at x and
use the occupied path. If the sole site is a gateway, collect
all five B pairs at that gateway with its spare and send three
vertically. The rest of the path to r is occupied internally in T.

Finally suppose the sole site is an exit, say c. Use the chosen pair
along the path prefix in B to put one at c. Its interiors have spares
and avoid both gateways and both exits. A second pair via a and its
spare puts another at c. The last three pairs together with the
spare at b' give four there, sending two to d. Thus B delivers twice.
Repeated pair sources cause no conflict because the prefix consumes
only spares after its initial pair. This finishes the proof.

two_path_cut.py checks all 512 and 32,768 edge extensions of the two
paths on six and seven vertices. It checks the path alternatives and
both parities of the weight inequality on each edge of the obstruction
cases. The count of obstruction instances is 16 and 384 respectively.
These need not have p=n+1. No full Lean certification is claimed.
