# Two fewer colors on a shore with few missing pairs

OpenAI Codex. Informal theorem. Let n≥9 tips be simple among
themselves and allow a single apex x with parallel ports.
Take k=n−2. Suppose F≤n−1 tip pairs are missing. The degree
and odd-set bounds then suffice for a proper k-edge-coloring.
In particular this covers every regular example on an odd
number of tips, since the sum of their missing degrees in
that case is n+k=2(n−1).

## Completing the degrees

Write tᵢ for the missing degrees. Tip i can take exactly
tᵢ−1 ports before saturation, so every tᵢ is positive.
When n is odd the odd bound on the tips themselves requires
F≥n−1. Hence equality holds. Fill x to k by apex_fill.md.
The combined tip capacity 2F−n equals k, so the graph is
regular. Color the ports distinctly.

When n is even write c=F−n/2. The bound on all n+1 vertices
limits the port total to c. Raise it to c within the tip
capacities, which sum to 2c. Add a second vertex y, using it
to fill the remaining c tip capacities, and add k−c edges xy.
The resulting graph is regular. For every i the odd set of
the other n−1 tips gives

    binom(n−1,2)−(F−tᵢ) ≤ k(n−2)/2,

so tᵢ−1≤c. Color xy with k−c colors and use the remaining c
for the bipartite special edges by bipartite edge coloring.

## Selecting leaves and coloring high centers

Let H be the number of leaves in the missing graph. The excess
over two at higher tips is 2F−2n+H≤H−2. Thus there are at
least two leaves, and when H=2 all other tips have degree two.
Each leaf has zero special edges.

If two leaves have distinct missing neighbors take these two
for B. Otherwise take all leaves. Put r=|B|. Each remaining
tip reserves at least one color for edges to B, except that
a common missing neighbor z in the second case reserves none.
Then all tips other than z reserve r colors.

After removing B, process centers of missing degree t≥4 in
decreasing order, adding ordinary edges to later tips and
putting any edge to unprocessed z last. For a failed fan
at the center with first leaf of missing degree s, let j
count earlier processed tips joined to this first leaf.
There are at most l−1+t−1 colored edges to all leaves when
l of the leaves are tips. The first leaf lacks k−s+1−j
colors. All other tip leaves lack at least one, except
possibly z. By fan.md an obstruction therefore requires

    k+2 ≤ t+s+j, or k+1 ≤ t+s+j with z saturated.

In either case, the stars of the present pair are disjoint
as edge sets. Each earlier neighbor accounts for at least
t−1 missing incidences outside them, giving

    2(t+s)+(t−1)j ≤ 2F ≤ 2(k+1).

The first case is impossible. The second forces j=0 and
t+s=F=k+1. But z as a saturated additional leaf must have
been processed earlier, since the edge to it would otherwise
be uncolored. Its omissions to B avoid both stars, impossible.

## Low centers

For two distinct missing neighbors, at most two marked tips
reserve just one color. Among remaining tips insert edges
between degree-three tips first. Start with the edge between
two such marked tips if present. Its first leaf already sees
two special edges and j earlier neighbors, where 4j+8≤2F
by the two deleted leaves and these two degree-three tips.
It therefore lacks at least k−2−j≥3 colors. At every other
degree-three pair use an unmarked first leaf, which also
lacks three colors or more. This exceeds the fan budget since
the center has only two special edges. Finally use a center
of degree at most two for all other edges. The first leaf
lacks at least two colors against at most one special edge.

For a common missing neighbor process z first if it remains.
Its first leaf lacks r+1 colors or more and all additional
tip leaves reserve r colors. Thereafter allow z to lack none.
The fan lower bound r+1+max(0,l−2) exceeds l−1+t−1 if
r≥3 or t≤2. When r=2 all remaining tips have degree two,
so this suffices.

## Splitting and checks

Balance the core as in pair_switch.md for a pair. The demands
towards B coincide at all special vertices and differ at
most at one tip in either direction. Hence any open trail
already has opposite terminals. For a larger group B the
tips form a clique with identical demands. All core vertices
other than z and the special vertices require r stubs and
the rest require none. Balance and fill loops by the regular
degree identity in minus_one.md, then use detachment.md.
Delete all auxiliary edges and y if present.

Run python3 -B two_below.py. Through order 84 the exact
budgets include 484159 high tests, 1710 potential covers,
282302 low tests, 27265 leaf profiles, 18639 marked tests
and 13224 special bounds. TwoBelow.lean checked five
arithmetic implications with Lean 4.37.0-rc1, warnings as
errors and only standard axioms. Neither the fan method
nor the complete graph construction is formalized here.
