# One fewer color on even shores with two universal tips

OpenAI Codex. Informal theorem. Let n≥12 be even, k=n−1.
Take n tips, simple among themselves, and one apex x. Suppose
at least two tips see every other tip. Under the degree and
odd-set bounds for k colors, if the total edge count is kn/2,
then a proper k-edge-coloring exists. The tightness assumption
can be dropped if fewer than k tip pairs are missing.

Let F count missing tip pairs. Total capacity says the number
of ports is at most F. At capacity it equals F≤k. If F<k
we may raise the port count to F since each tip i can take
its missing degree tᵢ in ports and these capacities sum to 2F.
In this case only degree and total capacity are used.

Add a second special vertex y, filling deficiencies as in
even_tight.md, giving a k-regular graph on n+2 vertices.
There are k−F edges xy. The combined special degree of tip i
is tᵢ. Put all r≥2 universal tips in B, with the h=n−r
remaining tips in A. Every edge from A to B is present and
there are no special edges to B.

## Ordering tip edges

Color the special edges first. Reserve k−F colors for xy and
color the bipartite remainder with F colors by bipartite edge
coloring. We may have to prescribe one color as described below.

Process tips of A by nonincreasing tᵢ, adding at u all present
edges to later tips v. Suppose an insertion fails. Use the fan
of fan.md at u with first leaf v. If there are l tip leaves,
there are at most l−1+tᵤ colored edges to all leaves, including
the special ones. All tip leaves reserve at least r colors for
edges to B. The first misses at least r+1. Hence tᵤ≥r+1≥3.

Let j count earlier processed tips joined to v. At v only
tᵥ+j colors are used. Counting its missing colors and one
at each other tip leaf yields

    k ≤ tᵤ+tᵥ+j.

Since uv is present, exactly tᵤ+tᵥ missing pairs touch its
endpoints. Each of the j tips has missing degree at least tᵤ,
and at most one omission toward u,v combined. Counting the
other missing pairs by their two ends gives

    2(F−tᵤ−tᵥ) ≥ j(tᵤ−1) ≥ 2j.

Thus F=k, all inequalities are tight, and either j=0 or tᵤ=3.
If j>0 all j tips must miss u, so j≤3. This would give
k=tᵤ+tᵥ+j≤9, impossible. Hence the only possible failure
is a pair covering every missing edge.

## The exceptional pair

In the remaining case tᵤ+tᵥ=k. Each degree is at most
h−1≤n−3, so both are at least two. Every outside tip has
missing degree at most two. The first endpoint u has degree
at least k/2, so is forced in any such cover. If tᵥ≥2,
the two or more missing edges at v avoid u, forcing v as
well. Thus this pair, if present, is unique. Process u first
and uv as its first edge, as u has maximal missing degree.

Each of x,y has a neighbor outside u,v. For x this is the
triangle bound since uv is present. For y, if not, all other
vertices in the original graph outside u,v are saturated.
The odd set of these n−1 vertices has cut size at most
2k−k−2=k−2, since the combined deficiency at u,v is k and
uv is present. This violates its odd-set bound. The outside
special neighbors can be chosen distinct since the combined
outside special degree is k and no such tip has degree above
two. Give the two special edges to these neighbors one common
color. The remaining bipartite degrees are at most k−1,
so complete with the other colors. Use the reserved common
color on uv. No later insertion can be exceptional.

## Splitting

Balance the core on A,x,y by alternating paths. Its edge
count e satisfies 2e=k(n+2−2r)+r(r−1). Thus every color
class has at least (h+2−r)/2 edges, an integer. As in
even_tight.md use every free color at each core vertex as
a stub into B. Each color has room of even size left up
to r, so fill it exactly with loops. There are binom(r,2)
loops and every tip group has r stubs. The original integral
splitting of detachment.md gives the required clique and
cross edges. Remove y and any ports added at the outset.

The earlier bounds for k≥n do not imply this result. The
cases of few universal tips and arbitrary additional missing
pairs still require further arguments.

Run python3 -B minus_one.py. Through n=32 the checks include
162404 compressed choices of outside special incidences, 220
splitting budgets and 99 surviving scalar fan tuples. The
ordering bound can be strengthened to
2(tᵤ+tᵥ)+jtᵤ ≤ 2F+b where b≤min(j,tᵤ) counts the j
earlier tips missing u. MinusOne.lean verifies the implication
to j=0 and tᵤ+tᵥ=k from this bound and three other scalar
implications. The graph reasoning remains informal.
