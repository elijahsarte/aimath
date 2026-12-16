# Small interior cuts are close

OpenAI Codex. Informal graph theorem in the setup of star_budget.md,
r≥2, j≥2 and k≥6j+5. Call an unoriented cut relevant if each shore
has at least two vertices of S and fewer than k interior edges
cross it. Larger cuts automatically pay the orbit demand, which
counts at most one per color. Singleton cuts are determined by
the number of holes at their row.

**Any two relevant cuts can be oriented to differ on at most two
vertices. If there are at least five distinct relevant cuts, one
set of vertices is within one toggle of every cut up to orientation.**

Write D(W) for the sum of k minus interior degree over W. Then
D(S)=k+2j. Furthermore D(W)≤2|W|+2j since each vertex has at most
two ports to u,v and there are only 2j−h extra holes. Let c(W)
count interior edges leaving W. Simplicity gives

    |W|(k+1−|W|) ≤ D(W)+c(W).

Partition S by membership in two chosen shores. Every cell has
boundary at most 2k−2. A cell of size between 4 and k−3 would
therefore give 4(k−3)≤3k+2j−2 by concavity, impossible. Call cells
of size at least k−2 large. There cannot be three large cells.
Indeed |S|≤3k−4 by the order bound and at least three exterior
vertices. For three large sizes s_i the numbers d_i=max(0,k+1−s_i)
are at most three and sum to at least seven. Summing the simplicity
bound just over positive d_i gives

    6(k−2) ≤ sum d_i s_i ≤ k+2j+4(k−1),

impossible. The boundary sum counts every edge separating cells
twice, and such edges cross at least one of the two cuts.

Any shore of size 2 through 9 violates s(k−s−1)≤k+2j−1 using
the local bound on D. Thus each cut has a large cell on each
shore. The two large cells must be opposite. Orient to put them
on the common inside and common outside. The symmetric difference
is the union of the remaining two cells, of total size at most
six, with boundary at most 2k−2. Sizes 3 through 6 contradict
s(k−s−1)≤2k+2j−2. This proves the first assertion.

Fix a reference shore and orient the others within two toggles
of it. Their mutual distances are at most four and hence at most
two by the first assertion and |S|≥20. Represent each by its
symmetric difference with the reference, including the empty set.
The doubles intersect pairwise and every singleton meets every
double. With no doubles use the reference as center. One double
allows at most four sets. Three doubles forming a triangle allow
only the empty set in addition. In every larger family containing
doubles there are at least two with a common center shared by all
doubles, and any singleton is that center. Toggle this vertex in
the reference to obtain the desired center.

close_cuts.py checks the endpoint inequalities for 19,764 parameter
pairs through k=500 and 75 nontrivial diameter-two families on
four coordinates. The proof above is independent of these finite
checks. The 26 cuts of transversal.md cannot all occur as relevant
cuts in this regime. Their abstract integrality gap does not
establish a graph obstruction.
