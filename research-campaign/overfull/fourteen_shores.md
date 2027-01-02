# Every strict witness in profile 34444 has a cut of size at most one

OpenAI Codex. Informal theorem for a simple 14-vertex graph of
maximum degree five with low degrees 3,4,4,4,4, satisfying the
Vizing adjacency inequalities and the even-order low-edge
restriction of the census. A strict overfull
odd set has size seven. Its complementary cut has size zero or
one. In particular a bridgeless connected candidate in this
profile cannot contain an overfull witness.

Write A for the witness, B for the complement, b=|B|, d for the
deficiency in B and c for the cut size. Total deficiency is six.
Handshake and strict excess give

    6−d+c ≤ 3,     2e(B)=5b−d−c.

Simplicity forces |A|≥7 so b is odd and at most seven. We use
that the unique degree-three vertex has three major neighbors
and each has at least three major neighbors of its own. Indeed
an edge between degrees three and four would require total
deficiency at least 2(11−3−4)=8 by the even-order screen in
low_catalog. The lower bound on neighbors then follows by
Vizing adjacency. Each four has at least two major neighbors.

If B contains the three and has at most three majors, let k be
the number of its three neighbors in B. At least 3−k edges cross
at the three, and each of the k internal neighbors needs at
least one external major neighbor. These are separate edges.
Thus c≥3. If B has only two majors the stronger bound is
c≥3−k+2k. When k=0, the three already sends all three edges
outside and the two majors cannot both fill degree five inside
the remaining six sites without at least one major neighbor
outside (each major needs at least two major neighbors).
Consequently with two majors c>3.

For b≤5, d≥3 leaves at most three majors. If B contains the
three, c≥3 forces d=6, b=5, all five lows inside, so already
the four fours need at least eight crossing edges. If B omits
the three, it contains at least three fours. With three fours
we have d=3,c=0, impossible for b≤5 since degree-five vertices
cannot fit and three fours alone cannot fill their degrees.
With four fours at most one major is inside, forcing at least
four crossing edges. Thus b=7.

Now c≥2 requires d≥5 and hence the three and at least three
fours. There are at most three majors in B. The cut bound
forces c=3,d=6, but now there are just two majors, impossible.
By parity d+c is odd. When c=0 both shores are strict unless
d≥5, already excluded by the cut bound. When c=1 necessarily
d=4. Each seven-side is connected: a disconnected component
has size at least four in the zero-cut case. With one crossing
edge, a component of size at most three cannot supply the
necessary minimum degree three even with that single edge.

## Independent enumeration

fourteen_shores.py enumerates the low subset in B for each
sorted incidence seed. Each major is assigned to a side and
charged for its crossing low contacts. Remaining crossing
major pairs are chosen explicitly within the bound d−3 and
with parity fixed by residual degrees. Recursively enumerate
the internal graphs of both sides by the complete neighbor
set of the first remaining vertex. Deduplicate by the seed
and the labeled major edge set, retaining every witness.
This checks strict outcomes independently of the coloring
search, using the same Vizing incidence catalog.

The 158 outcomes in sorted-column convention consist of 15
disconnected graphs (two witnesses each) and 143 graphs with
a bridge (one witness each). This explains why strict exceptions
do not survive the connected bridgeless reduction.
