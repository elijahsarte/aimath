# One additional missing pair on odd shores

OpenAI Codex. Informal theorem. Take odd n≥13, one apex x
and n tips, simple among themselves. With k=n−2 colors and
at most n missing tip pairs, the degree and odd-set bounds
suffice for a proper coloring. The new case is F=n.

## A double ordinary edge

Fill x to degree k as in apex_fill.md. At tip i write tᵢ
for the missing degree and pᵢ for the port multiplicity.
The deficits tᵢ−1−pᵢ sum to two. The odd set obtained by
removing one vertex forces its deficit to be at most one
by counting internal edges. Thus two tips A,B have unit
deficit and all others are saturated. If AB is missing,
restore it and use the regular odd case of two_below.md.
That proof after regularization uses just the degrees and
F=n−1. Otherwise give AB a temporary second copy.

Color all ports distinctly. Give the extra copy any color
absent at both ends. This is possible since the present
edge AB gives p_A+p_B≤k−1 by the triangle bound. Count
ports and the temporary copy as extras. Each tip has tᵢ−1
extras, exactly as in two_below.md.

## Reserving a possible covering pair

If a present pair uv meets all n omissions, then tᵤ+tᵥ=n.
Each outside tip misses one or two centers. Exactly two
outside tips miss both, and all others are leaves. No leaf
can have a deficit. The two sites of deficit cannot be the
two common neighbors, since then pᵤ+pᵥ=k, violating the
triangle bound. A center and a common neighbor form a
missing pair, already handled. Thus A,B are precisely u,v.
This also proves uniqueness. Their combined port count is
k−2. Use the two free colors for the two copies of uv.
Process the larger center first, treating the ordinary uv
as the first insertion. All other tips have missing degree
at most two, so this respects the order.

## Removing tips

Write H for the leaf count. The excess above two of the
high missing degrees equals H. For H≥2 use the choice of
removed group from two_below.md, with two leaves at distinct
partners if possible and otherwise all leaves. No leaf is
incident to an extra. In the covering case both centers
remain because each has two common missing neighbors.

For H≤1 the only possible degree above two is a single
three. Find a missing edge between two saturated degree-two
tips. The number of omissions incident with the leaves,
the possible three and the two deficient tips of degree
two is at most 4H+4<n. Remove the endpoints of this missing
edge. Each has one port and one remaining omission. Their
demands on the core agree except for at most one ordinary
difference in each direction.

## Coloring the core

Use the insertions from two_below.md for centers of missing
degree t≥4. As there, with first leaf of missing degree s
and j earlier ordinary neighbors at the leaf, the bound is

    2(t+s)+(t−1)j ≤ 2(k+2).

A failure without a saturated additional tip leaf requires
k+2≤t+s+j. Hence j=0 and t+s=n, precisely the ordinary
edge already reserved. The precolored copy counted as an
extra does not enter j. The reserved ordinary edge affects
no other first leaf at the first center.

With a saturated additional leaf z, the weaker inequality
k+1≤t+s+j forces j=0 and at most one omission outside the
two stars. Indeed (t−3)j≤2 and for t≤5 and j>0 we would
have t+s+j≤11<k+1. But z misses all removed tips, at
least two omissions outside these stars. This excludes the
failure even if z entered the fan on a temporary edge.

Finish the low centers as in two_below.md. For two different
partners only the edge joining two marked threes needs early
insertion. This requires H≥2, so 4j+8≤2n and k−2−j≥3.
For a common partner z, process it first if still present.
The only new difficulty is r=2 removed tips with remaining
threes. Here H≤2 and there are at most two threes. If both
remain insert their mutual edge first if present. Its first
leaf lacks at least k−2−2≥4 colors since at most two tips
have been processed (the high centers of degree at least
four and z). This pays for the possible saturated leaf.
Every later edge can be centered at a tip with at most one
extra. For a group of size r≥3 the original argument works.

Balance and split as in two_below.md, using pair_switch.md
also when the two removed tips each have one port. The
temporary copy has both endpoints in the core. Delete it
and any added ports after completing the coloring.

Run python3 -B one_extra.py. The exact integer tests through
n=51 cover 5660 high-center budgets, 580 double-color
reservations, 2320 nonedge cases and 580 triangle exclusions.
OneExtra.lean checked five arithmetic implications with
warnings as errors and only the standard axioms. The graph
construction and fan arguments remain informal.
