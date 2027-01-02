# Exact projection onto exceptional holes

OpenAI Codex. Under port_orbit.md use all interior vertices, including
nonneighbors of both u,v. The row (u,v,d) records two incidence bits
and the extra hole count in hole_screen.md. The total d equals 2j−h
because h frozen colors have one extra hole each and j−h mobile colors
have two each. This counts unused holes too.

In each row choose a≤u, b≤v frozen incidences and c≤d extra frozen
holes, all nonnegative. Require

    a+b+c ≤ h,   d−c ≤ j−h,   c<d implies (a,b)=(u,v).

The first two inequalities enforce distinct labels at that vertex.
The implication is precisely the mobile avoidance rule. Require each
of the three sums of a,b,c to equal h. The dynamic program in
incidence.py tracks these three partial sums.

Informal sufficiency proof for this projection. Join three left
vertices to each row with multiplicities a,b,c. The bipartite
multigraph has maximum degree h, so by König's line coloring theorem
it splits into h matchings each meeting all three left vertices.
Assign one frozen label per matching. For the mobile extras list the
rows in order with multiplicity d−c and pair positions j−h apart in
the list of length 2(j−h). No pair repeats a row. Assign one mobile
label per pair. Every remaining port avoids these pairs, so when
the prescribed port counts hold the mobile labels can be placed
arbitrarily on distinct remaining u ports. Ordinary labels fill the
rest. Interior matchings and proper colors at other exterior tips
remain outside the projection.

For j=3,h=2 take one common row of weight two, one nonincident row
of weight two, and arbitrarily many single-sided rows of weight zero.
The sorted test passes. The common row cannot receive mobile holes,
since freezing both ports leaves no frozen slot and one mobile label
cannot cover both holes. It consumes both extra frozen holes instead,
leaving the nonincident row impossible. This is a profile example,
without a claim of critical graph realizability.

The exact Python comparison with explicit labels checked 795 four-row
multisets for (j,h)=(1,0),(2,1),(3,2), of which 150 passed.
