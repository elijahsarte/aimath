# Splitting two vertices with arbitrary prescribed incidences

OpenAI Codex. Conditional construction. Let G be a loopless k-regular
multigraph of even order. Let a,b be any two vertices, allowing
parallel edges everywhere. Suppose the induced graph H after removing a,b admits a
proper k-edge-coloring. We seek to extend some such coloring.
The method below succeeds under an extra path condition.

Write h for the even order of H,
and d for the multiplicity of ab. A k-coloring of H can be
balanced by alternating paths as in zero_split.md. Since

    |E(H)| = k(h/2−1)+d,

there are d perfect colors and k−d colors missing exactly two
vertices apiece. Give the perfect colors to ab. Each other
color must be used at one edge to a and one to b.

## Paths of missing colors

Make an auxiliary graph on vertices of H with one edge of its
own color for each pair of missing vertices. The auxiliary
degree at v is the sum of the prescribed multiplicities va,vb.
Pair incidences locally at v until the excess of one prescribed
side over the other remains unpaired. Assign a required sign
to each such terminal, plus for a and minus for b. All terminals
at a vertex have the same sign. The total numbers of plus
and minus terminals agree because the prescribed degree sums
are both k−d.

The local pairs decompose the auxiliary edges into closed
trails and open trails between terminals. We want opposite
signs at the two ends of each edge and at the two incidences
of each local pair. Closed trails admit these signs. On a
trail of length l with two terminals, there are 2l−1 sign
reversals, so precisely the opposite terminal signs work.

## Exchange when two trails have the wrong endpoints

If any trail joins two plus terminals then another joins two
minus terminals, by equality of the totals. Choose one of
each. If they share a vertex, exchange the continuations of
the two trails there. In detail, cut both at occurrences of
the common vertex. At two internal occurrences cross-pair the
four ends. At a terminal and an internal occurrence pair the
terminal incidence to one of the two internal incidences and
make the other incidence the new terminal with the same sign.
Two terminal occurrences of opposite signs cannot coincide.
The two new trails now have opposite terminals each, and all
local pairing counts are unchanged.

Otherwise they are vertex-disjoint. Take one auxiliary edge
of color i on the first trail and one of color j on the
second. In H the union of these two color classes has exactly
four endpoints, the four distinct missing vertices.
If a path joins endpoints missing opposite colors, interchange
i,j along it. This keeps the two sizes fixed and crosses the
two auxiliary edges. The local pairs at the four vertices
attach to the new incidences in place of the old ones.
Both new trails now have opposite terminals. Use this step
only when such a path exists.

Each successful change decreases the number of bad trails by
two. Thus this proves the extension when a choice satisfying
one of these two exchange rules exists at every bad stage.
In particular if there is at most one vertex with nonzero
excess of either one sign, and its excess is at most one,
no bad trails are possible. More generally a failure with a
minimum number of bad trails forces a pair of disjoint bad
trails, with every two colors from opposite trails producing
two paths whose ends each miss the same color. Swapping along
one such path leaves a perfect color and a color missing
four vertices. The resulting coloring does not directly
extend. The opposite-color condition cannot be dropped from
this proof.

## Failure of the unconditional extension

Run python3 -B pair_switch.py. The Petersen graph is written
with an outer pentagon 0 through 4, an inner pentagram on 5
through 9, and a matching joining corresponding positions.
The exact enumeration finds no proper three-edge-coloring.
After deleting vertices 0 and 1 there are 18 labeled core
colorings of which 12 are balanced. After deleting 0 and 2
there are 36 of which 12 are balanced. At every balanced
coloring in either case the plus and minus trails are disjoint
and bad. For all 12 and 24 respective choices of opposite
trail edges, no bicolored path joins vertices missing opposite
colors. Thus the extension cannot hold for all regular graphs.
The example is outside the dense regime of minus_buffer.md.
