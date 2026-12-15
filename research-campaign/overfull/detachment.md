# Removing the first obstruction by detachment

Informal theorem in the setting of fan.md. Put q=k−t≥2. Assume no
triangle spans more than k edges. A proper k-edge-coloring exists if
either every exterior multiplicity is at most q+1, or k≤2q(q+1).
In particular this handles all complete exteriors in this range of q.
An interior coloring is still needed in a tight-set application.

Take a minimal obstruction as in fan.md, updating t and q after
removing isolates. Both alternatives persist. At least s≥q+2
exterior vertices are saturated and each needs at least q+1 ports.
Start A with the a vertices with at least two ports. Put

    E = Σ max(0,m(v)−q−1).

The port budget gives 2a+s(q−1)+E≤k. For each v in A with positive
excess m(v)−q−1, mark that many distinct exterior nonneighbors of v.
They exist by the degree cap. Move all marked vertices to A, which
now has size h≤a+E. The remaining R=t−h vertices B have at most
one port apiece. We may complete every A–B edge and every edge of B,
retaining the original graph on A. Indeed each overloaded vertex
still has all its required nonneighbors in A.

We have 2R≥k+s(q−1)−2q−E. In the first alternative E=0 and
s(q−1)≥2q. Otherwise E≤k−s(q+1), giving 2R≥2q(s−1)≥k.
Thus R≥h+1 and qR≥k.

Color the proper subgraph on A and x by minimality. At each vertex
of A choose R distinct free colors. At x choose as many distinct
free colors as there are ports to B. Regard these as stubs to a
single merged B. Each color c has load L_c≤h+1≤R. Allocate
R(R−1)/2 loops to the merged vertex, giving each color at most
floor((R−L_c)/2) loops. This is possible since

    Σ floor((R−L_c)/2) ≥ (kR−(h+1)R−k)/2 ≥ R(R−1)/2.

For the last inequality use k−h−R=q and qR≥k. Each color has
degree at most R at the merged vertex, counting a loop twice.

## Integral splitting

With r vertices left to split off, form a bipartite multigraph of
groups versus colors. Each group is a previously exposed vertex
(including x), with one edge per stub in its color. A loop group has
one edge per loop in its color. Select at most one edge per ordinary
group, exactly one if it has r stubs, exactly r−1 edges from the loop
group, and at most one edge per color, exactly one for colors with
merged degree r. These requirements are feasible fractionally by
giving each stub weight 1/r and each loop weight 2/r. Integral flow
with integer lower and upper capacities yields an integral selection.

Join the new vertex to all selected stub owners with their selected
colors. Replace each selected loop by a stub from the new vertex in
that color. Each selected color loses exactly one merged degree.
Every ordinary group except possibly x now has r−1 stubs, x has at
most r−1, and (r−1)(r−2)/2 loops remain. This proves the induction
down to zero. The resulting B vertices have all prescribed edges,
up to permutation to put the single ports at their original vertices.
Restricting to the original graph contradicts minimality.

The executable detach.py checks 18 explicit colorings for q from 2
through 10, including the first surviving fan profiles and variants
with one additional port. The first attempted matching only saturated
mandatory groups. It failed the merged color degree check. The final
algorithm also augments to cover mandatory colors. Its greedy core
coloring is specific to the examples. The proof uses minimality for
general cores. No unrestricted coloring theorem is claimed.
