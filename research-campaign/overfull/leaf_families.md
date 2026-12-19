# Equal port counts with a common missing neighbor

OpenAI Codex. Informal theorem for even n≥20, k=n−1.
At total capacity kn/2 and under the degree and odd-set
bounds, three or more leaves in the graph of missing tip pairs
suffice for a k-edge-coloring. In fact two leaves suffice if
their port counts coincide. A universal tip is unnecessary.

Use periodic.md if a universal tip exists. The completed graph
has special vertices x,y as in two_leaves.md, and the number
F of missing pairs equals the degree of each special vertex
toward tips, at most k. Each leaf has one special edge.
Group the leaves by which special vertex they see. When a
group contains two leaves with different missing neighbors,
apply two_leaves.md. Otherwise choose a largest group of
size r≥2 as B and name its special vertex x, interchanging
the special vertices if needed. The only tip missing edges
to B is a vertex z that misses them all. The remaining tips
A other than z reserve r colors each. The vertex x reserves
r colors too. The desired split is now the elementary one
in detachment.md since every group has zero or r stubs.
Use balance and exact loop filling as in minus_one.md.

## The extra cost at a saturated leaf of the fan

Color the special edges first, reserving a color on the
unique exceptional covering pair if needed, as in two_leaves.md.
Here the term covering pair refers only to a present pair
meeting all k missing pairs when F=k. The argument is
symmetric in x,y, even if they were interchanged.

Insert edges at centers u of missing degree t≥3 in
nonincreasing missing degree order. Let v be the first fan
leaf, of missing degree s≤t, and j the number of earlier
tips joined to v. In a failed insertion the original fan
argument gives k≤t+s+j unless z occurs as an additional
tip leaf and has no missing color. In the original bound
the argument of minus_one.md applies in full. In the
exceptional situation just described,

    k ≤ t+s+j+1.

Indeed only one additional leaf need be allowed zero
missing colors. In this situation z is adjacent to u.
It has already been processed since otherwise z could
not be joined to u by a colored edge. At a step after
the reserved first edge, an edge to z might instead have
been colored earlier in the same block of insertions at u.
Choose the edge to z **last** in each such block if z
is still unprocessed. This rule needs the following exception
when the reserved first edge itself joins u and z.

If uz is the reserved covering pair, then every missing
edge meets u or z. Every other tip has missing degree one
or two. Since z is the second endpoint, it has at least
two missing neighbors. To become saturated immediately
after uz it would need t_z=k−1, greater than the first
endpoint's degree. Until z itself is processed, no other
high center intervenes, and no further edge incident to z
is added in the first block. Thus the exceptional situation
requires z to have been processed earlier in all cases.

Consequently t_z≥t. Let b count earlier neighbors of v
missing u, so b≤min(j,t). Counting incidences outside the
two missing stars at u and v gives

    2(F−t−s) ≥ jt−b+2.

If z is among the j neighbors, the two edges from z to
B each contribute an extra end at a vertex outside that
list. Otherwise z misses v, but has at least t−1≥2
incidences outside the stars, none counted at z in the
list. This proves the inequality in either case.

It follows that jt−b≤2j. For j>0 this forces t=3 and
b=j≤3, giving k≤10. For j=0 we have t≥(k−1)/2,
and z has at least t−1 incidences outside the stars
against at most one missing edge there. Both are impossible.

## Finishing at low degree

If z has degree two in the missing graph, process z first
among the remaining tips. Its first leaf reserves r colors,
and every other tip leaf reserves at least one, so the fan
argument works. We may now allow z to cost one additional
free color in any later fan. Every first leaf still has
r+1 missing colors or more. With l tip leaves, we have at
least r+l−1 missing colors against l−1+t at a center
of missing degree t. This suffices for t=1 or r≥3.
Moreover if a center has an edge to x, either x is a fan
leaf contributing at least r additional missing colors,
or this edge cannot count toward the upper bound. Hence
a center with such an edge always works at t=2,r=2.

Only the case r=2 remains. Write L for the total number
of leaves of the missing graph. Since we took a largest
group, L≤4. The sum of the excesses over two at high tips
is 2F−2n+L≤L−2≤2, so there are at most two high tips
and their combined missing degree is at most six. The
number of edges from x to tips is F≥n−2. At most six
meet high tips, at most four meet leaves and at most two
meet z if it has low degree. Consequently at least three
unprocessed degree-two tips have an edge to x.

Insert first all remaining edges whose endpoints both have
degree two in the missing graph and no x edge. Either endpoint
still has an uncolored edge to one of those three tips since
it misses at most two. Thus the first fan leaf has at least
four missing colors, paying for the one possible saturated
leaf. For every later edge we can center at a leaf of the
missing graph or at a tip with an x edge. This completes
the construction.

Run python3 -B leaf_families.py. The exact budgets through
k=101 include 2730 candidate fan inequalities before the
extra cost, 344078 low-center bounds, 168 reserve tests
and 2436 splits. No Lean graph claim.

Since 2F≤2n−2, without an isolate in the missing graph
there are at least two leaves. With exactly two, all other
degrees equal two and F=k. Thus the remaining case at total
capacity has one path with opposite special assignments at
its ends and a possibly empty collection of cycles.
