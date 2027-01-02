# The three terminal deficiency-six profiles

OpenAI Codex. Informal extension of fourteen_shores.md. Assume
the same Vizing and even-order low-edge restrictions. For
profiles 3344, 34444 and 444444 every strict witness is a
seven-set. Its cut has size at most two, and size two requires
3344 and a K₄ of majors on the complementary side.

Write B for the complement, b for its size, d for its deficiency,
c for its cut. As before b≤7 is odd, d≥3+c. No three meets a
low vertex. A four has at least two major neighbors. Every
major has at least two major neighbors and at least three if
it meets a three.

If B has a three but at most three majors, counting its external
neighbors and the external major neighbors needed by its internal
neighbors gives c≥3. Thus d=6 and all low vertices are in B.
For b≤5 there is at most one major if all lows include a three,
so the threes and fours need more than three external major
neighbors in total. If B has only fours among its lows and b≤5,
then at least three fours are inside. With exactly three we have
c=0, impossible by the degree bound on this small side. Four
or more have at most one major inside and need at least four
external edges. This proves b=7.

For 34444 see fourteen_shores.md. For 444444, c≥2 requires at
least five fours on B. They require ten or more major contacts,
but the at most two internal majors can provide at most six,
so c≥4 is impossible under d≥3+c.

For 3344 a cut of size three requires all four low vertices
in B with three majors. Let k count internal incidences from
the two threes to the majors. At least 6−k edges leave at the
threes. At least ⌈k/2⌉ internal majors touch a three, so each
needs an external major neighbor. Thus c=3 forces k=6 with
exactly three edges leaving at the majors. Each major must
then meet both threes, both other internal majors and its
external neighbor. No major can meet either four, impossible.

Finally c=2 forces d=5 by parity. Both threes and one four
are inside B, with four majors. There are no edges among those
three lows, and each major has at most two internal low
neighbors since any triple would include a three. The ten
low contacts require at least eight internal contacts, so all
four majors are tight and both crossing edges leave at lows.
The remaining three neighbors of each major form the K₄.
In particular neither shore is saturated in the two-cut case.

## Exact direct generation

The routine shore_direct.py builds the sorted incidence columns
with a chosen side for each major. It branches on all masks
of cardinality at most two if touching a three and at most
three otherwise. It charges all crossings, including fixed
low edges, against d−3. A remaining demand in excess of the
number of available same-side columns requires that many
additional crossings. This test and the total slot count
are necessary even before imposing adjacency. Complete the
major edges by the exact two-side recursion of fourteen_shores.py.
Multiple witnesses are retained under one configuration key.

| Profile | Disconnected | Bridge | Two-edge cut | Total |
|---|---:|---:|---:|---:|
| 3344 | 2 | 171 | 396 | 569 |
| 34444 | 15 | 143 | 0 | 158 |
| 444444 | 109 | 219 | 0 | 328 |

These are sorted-column counts, including two witnesses on
each disconnected graph and one on each other graph. The 28
low-stratum totals agree individually with the historical
coloring logs. These counts supply an independent strict-set
check, not a second coloring proof. No Lean promotion.

## Common scalar certificate

In SevenCut.lean write t,f,m for the counts in B of threes,
fours and majors, and k for the number of internal edges at
threes. Let q count distinct majors touched by those edges.
Then k≤2q and if t=1 even k≤q. Those q majors can supply
at most two low contacts each, all others at most three.
Consequently 3t+2f+q≤3m+c. When m≤2 every major needs at
least one external major neighbor. When m≤3 the q touched
majors each need an external major neighbor, separate from
the 3t−k crossing edges at threes. These and the odd size
and parity inequalities suffice for the conclusion in
classify. With c=2, twoCut verifies the final edge count.
The graph interpretation of the hypotheses remains external.
