# Reserving the entire first star on odd shores

OpenAI Codex. Informal theorem. Take odd n≥15 and k=n−2
with one apex x and n tips simple among themselves. Under
the degree and odd-set bounds there is a proper k-edge-coloring
whenever the number of missing tip pairs satisfies

    F ≤ n + min(floor((n−14)/8), floor((n−9)/9)).

The earlier one_extra.md covers F≤n. We use the pair theorem
in OddDeficits.lean and the fan budgets of even_band.md.
The reduction to a clique and the coloring of its temporary
edges below also work without the upper bound on F.

## Reduction

Fill x to degree k by apex_fill.md. Add ordinary tip edges
until maximal subject to the bounds. F can only decrease.
Use one_extra.md if applicable. Henceforth F=n+d with d≥1.
Write tᵢ for the number of missing neighbors and pᵢ for the
number of ports. The deficits mᵢ=tᵢ−1−pᵢ sum to 2L where
L=d+1. Omitting a tip gives an odd set with slack L−mᵢ.
Equality mᵢ=L allows an immediate solution. Color that odd
set by small_minus.md with n−1 tips and k colors. Every
color misses exactly one vertex, so assign the edges to the
omitted tip using those free colors.

Assume all mᵢ<L. A tight odd set containing x and either
two or n−3 tips also solves the problem. Both the interior
and the contracted exterior have at most k tips with all
parallel edges at one apex. The contraction inherits the
degree bound by tightness and the odd-set bounds by expanding
the contracted vertex. Color both graphs by even_small.md.
Each internal color misses one vertex, allowing the distinct
exterior crossing colors to be permuted to agree with available
colors there. This is the usual tight-set gluing.

The deficient tips U now form a clique. Adding an edge between
two of them would preserve all bounds. Indeed smaller odd
sets of tips alone have size at most k, and the whole tip
set has slack L. For x with s even tips, 4≤s≤n−5, a clique
with k ports fits since s+1+2/(s−2)≤k. All other nontrivial
odd sets were addressed above. Thus maximality proves the
claim.

## Coloring a prescribed star

Let S be the saturated tips, J the number of missing pairs
inside S, and p(U) the number of ports in U. Counting missing
incidences at S gives

    F+J = |S|+k−p(U),    k−p(U) = |U|+d+J ≥ L+2.

The inequality uses |U|≥3 since each deficit is below L.
Pair the deficits inside U using OddDeficits.pair, creating L
temporary edges. All duplicate ordinary edges. The resulting
graph is k-regular.

Give every port a distinct color. We can now color all ordinary
and temporary edges at any one tip u. Assign them bijectively
to the colors unused at u. In the assignment problem, edges
to v have all such colors available except the ports at v.
A set involving two neighbors sees the whole palette at u
since port colors are globally distinct. For just one neighbor
the triangle bound suffices for a single edge. For multiple
edges both u and v are deficient, so there are at least L+2
available colors and at most 1+mᵤ≤L edges. This proves Hall's
condition.

Greedily color the remaining temporary edges, using distinct
colors absent at all ports in U and avoiding the colors of
the mᵤ already colored temporary edges. For each edge at most
two more colors are forbidden by ordinary edges to u. This
leaves at least L−mᵤ choices before accounting for earlier
greedy choices. If no first star is desired simply color the
L temporary edges distinctly from the same pool.

## At least two leaves in the missing graph

Use B and the insertion order of even_band.md. All missing
leaves have no extras, where extras are the ports and temporary
edges. If a center of missing degree at least four exists,
color the entire star at a tip of maximum missing degree by
the preceding argument before deleting B. Regard that tip
as processed first. The number of colored extras at every
tip is tᵢ−1. In any subsequent failed high insertion the same
fan argument forces t+s≥n−1 where t≥s are the missing
degrees of the center and first leaf. This uses only the
high inequality in EvenBand.lean, without its special-edge
cap hypothesis for uniqueness.

The first center is distinct from both tips and has missing
degree at least t. It misses at most two edges toward the
two stars, so 2t+s≤F+2=n+d+2. This contradicts n≥8d+14.
The low-order argument of even_band.md applies directly.
Temporary edges count among the extras even when a parallel
ordinary edge is in the fan.

## At most one leaf

Write H for the number of leaves and E=2d+H for the excess
over two among higher tips. There are at most H+3E omissions
incident to leaves or tips of degree at least three. Deficient
degree-two tips account for at most 4L further omissions.
Since n≥9d+9 we have

    H+3E+4L < n+d.

Choose a missing pair of saturated degree-two tips as B.
They each have one port and one remaining omission. Color
the extras without a prescribed star. Insert edges at all
higher tips and the at most two tips missing a member of B
first, exactly as in the window argument of even_band.md.
There is at most one tip missing both members. After these
insertions each center has at most one extra and each first
leaf lacks at least three colors, enough even if one additional
tip leaf is saturated.

In either case all temporary edges lie in the core. Balance
and split as in even_band.md and delete the temporary edges,
the added tip edges and any added ports.

Run python3 -B odd_band.py. The exact tests cover 17250
deficit partitions with center choices, 132765 greedy steps,
54350 high budgets and 1060 pair-selection bounds. OddBand.lean
checked five scalar implications with warnings as errors and
only standard axioms. The graph argument remains informal.
