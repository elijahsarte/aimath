# Removing the density condition on even shores

OpenAI Codex. Informal theorem. Let n=2m≥22. A loopless
multigraph on n tips and one apex x, simple away from x, has
an n-edge-coloring if and only if the following hold.

* Every degree is at most n.
* The total edge count is at most n²/2.
* Each triangle has at most n edges counting multiplicities.

Necessity follows by counting matchings. Together with zero_fan.md
and the earlier positive-gap results this gives the degree and
odd-set criterion for every shore of order n≥22 with k≥n colors.
This result concerns the contracted exterior only.

## Filling and marking

If the tips miss at most m pairs use even_tight.md. Otherwise
raise the number of ports to n. If necessary choose new sites
first to attain support at least three. All zero tips have room.
The only case with insufficient additions to reach three, when
adding at least one port, starts with n−1 ports on one tip.
Put the last port at a nonneighbor of that tip, which exists
by degree. Thus triangle bounds persist. In all cases total
tip capacity exceeds n.

Let z count zeros after filling. Each positive site i marks
pᵢ−1 distinct nonneighbors, possible by degree. If two sites
carry all ports, ensure their pair is marked. It is missing by
the triangle bound and one can mark it. If a single site carries
all ports it marks all other tips. Keep only marked missing
pairs, giving F=z−M with M the number of mutual marks. If F≤m
restore enough of the original missing pairs to reach m and
apply even_tight.md. Hence assume F>m.

Let W count zeros receiving at least two marks, D those receiving
one. Take B to be the remaining zeros together with the singly
marked ones. Then B is a clique, each vertex misses at most one
core tip, and with A its complement among tips we have

    r=|B|=z−W,    h=|A|=n−r,    2r≥z+D,    r≥W+D.

Write tᵢ for total missing degree, Dᵢ for missing degree into B.

## Many detachable zeros

Suppose r≥m. Color A and x with n colors by private_marks.md
since r≥2, the degree bound holds and all requisite triangle
nonedges persist. Each color occurs at x, so at most h−1≤r
core vertices are free in any color. At every tip i in A
assign r−Dᵢ distinct free colors to the stubs into B, calling
the remaining free colors omissions. At x there are none.
The total number of omissions is

    2F−r−D ≥ n−r−D = K.

Indeed the total tip deficiency from n is 2F and the tips of B
account for r+D. Maximize the number o of colors with an odd
number of omissions. If o<K, some color is omitted at least
twice. At any tip omitting this color there is an even stub
color since there are at least r−D≥K stubs. Exchange the two.
If the repeated count was even this increases o by two. If odd,
it was at least three, and the exchange preserves o leaving
a positive even count, to which the even case applies. Thus
o≥K.

With Lᵢ stubs in color i, r−Lᵢ is odd exactly when its omission
count is even since h+r is even and there are h+1 core vertices.
At most n−K=r+D colors lose a slot. Since the residual sum is
r²+D, at least binom(r,2) loops fit. Finish by the aggregate
splitting in private_marks.md, permuting B to place omissions.

## Fewer detachable zeros

Suppose r<m. Then W=z−r>F−m≥1. Insert F−m temporary edges
from a cycle on the W repeatedly marked zeros, using parallel
copies for a two-cycle. Every such zero has slack at least
three and receives at most two incidences. This restores total
capacity n²/2. Add y to fill every deficiency as in even_tight.md.
Now x and y are nonadjacent. At tip i the combined special
multiplicity is 1+tᵢ−aᵢ with aᵢ its temporary degree. Color
the bipartite special edges on the core with n colors.

For any tip edge uv to insert, including temporary copies,
the underlying pair is present in the original tip graph after
enlargement. Hence tᵤ+tᵥ≤F. We have

    (tᵥ+Dᵤ)+(tᵤ+Dᵥ) ≤ F+D ≤ z+D ≤ 2r.

If equality holds throughout, every missing pair meets u or v,
every repeated zero has exactly two senders, and M=0. At least
one repeated zero is outside the pair. Otherwise W=2, u and v
are these zeros and all marks go to them, giving z=4 contrary
to F>m. Both senders at that outside zero must be u and v.
Thus both endpoints are positive and they are the unique
possible exceptional pair, since they are determined by the
senders at any repeated zero. There are at least three positives,
as two alone would have a marked pair. Insert this exceptional
edge first. The total number of special incidences there is
2+tᵤ+tᵥ≤2+z<n, so a common color is free.

All other insertions satisfy (1) of even_tight.md strictly.
Every Dᵢ≤D≤r−W<r. The same fan argument works because at
center v the special edges plus all temporary edges together
number only 1+tᵥ. With l tip leaves there are at most l
original edges to these leaves and one joining edge is
uncolored, giving at most l+tᵥ relevant colored edges even
when the insertion itself is temporary.

Balance the core as in even_tight.md. The same regular count
holds because all temporary edges are in A. At each tip of B
there is one edge to y plus one extra if it misses an A tip.
There are no x stubs. In the splitting network with s vertices
still merged and d omissions outstanding, the original A
groups have hs−d stubs. Require h or h−1 as in private_marks.md.
The y group has s+d stubs and may send one or two. The same
fractional flow is feasible. In every integral selection the
previously detached tips send one each and the loops send s−1.
Since every color must be selected, the original groups and
y together send h+1. Thus y sends two precisely at an omission.
The updated counts and disjoint omission condition persist.
Permute to place the omissions, delete y and all temporary and
added edges. This completes the informal proof.

Run python3 -B even_marks.py for the finite scalar audits
through n=44. They include 191123 exchange profiles, 9450
temporary profiles, 755 numerical equalities and 1281078
split updates. A separate sender test with four possible
senders and two through four repeatedly marked zeros checks
6156 examples of the exceptional cover restriction. No Lean
claim for the graph theorem or these checks.
