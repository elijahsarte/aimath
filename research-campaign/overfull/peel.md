# One perfect matching repairs four private omissions

OpenAI Codex. Informal theorem. Let n≥13, k=n−2 and let the
graph have n tips simple among themselves and one apex x with
possible parallel edges. Assume the degree and odd-set bounds.
A proper k-edge-coloring exists if the number F of missing
tip pairs satisfies

    F ≤ n + floor((n−13)/2).

The new case is when the missing graph has at most one leaf.
The argument works even when all pairs with equal special
demands have disjoint missing neighborhoods. We take out
one full color to remove two of the four conflicting demands
before splitting the pair.

## Choice of two tips

Use two_below.md for F<n and one_extra.md for odd n with F=n.
Complete as in broad_band.md, including the maximality and
tight set reductions of odd_band.md for odd n. Apply the
two-leaf part of broad_band.md if possible after the reduction.
Hence write F=n+d with n≥2d+13 and H≤1 leaves. Missing
degrees tᵢ are positive. Their total excess over two at higher
tips is E=2d+H. There are at least n−H−E≥11 degree-two tips.

On even shores classify these by the endpoint x or y of
their one special edge. On odd shores classify them as
saturated with one port to x or deficient with one unit
of deficit. Choose a class with at least six tips. If
there is a pair in it adjacent or sharing a neighbor in
the missing graph, use such a pair for B. Otherwise choose
any pair from it. Write B={a,b}. For even n rename the
chosen special vertex x. For odd n and a deficient pair,
pair their deficits together first by the prescribed-pair
rule in odd_band.md and OddDeficits.lean. All remaining
temporary edges are internal to the core outside B. The
two tips now have identical special demands and the
resulting graph is k-regular of even order.

## A dedicated color when necessary

If each member of B has at most one private omission outside
B, remove no color. Otherwise they each have two, all four
distinct, since their missing degrees are two. Match a to
one private omission of b and b to one private omission of a.
For even n match x to y, possible since k−(n/2+d)≥1.
For odd n include a port of x to a tip outside B and avoid
that tip in the two previous choices. Such a port exists
since B takes at most two ports.

There remain m=n−4 or n−5 tips respectively, an even number.
Any two have original missing degrees summing to at most
E+4. Their ordinary degrees in the remaining simple graph
therefore sum to at least

    2(m−1)−(E+4) ≥ m.

This ensures a perfect matching. Indeed in a maximum matching
leaving two vertices uncovered they are nonadjacent, with all
neighbors covered. Each matching edge contributes at most two
to their combined degrees or there is a length-three augmenting
path. The sum would be at most m−2. Use this perfect matching
to complete the dedicated color and remove all its edges.
There is now at most one private omission on each side, as
the two tips matched to B now lack both edges to B.

## Coloring the remaining core

Write K=k or k−1 for the remaining palette size. The graph
before deletion of B is K-regular. Color its extras first.
For even n the bipartite edges at x,y still fit in c=n/2+d
colors and xy needs K−c further colors. For odd n the ports
receive distinct colors. At least L+1 of these colors avoid
all ports at deficient vertices by odd_band.md, since at
most one color was taken out. Assign distinct such colors
to the L temporary edges. Delete B, keeping its outstanding
degree demands as reserves at the remaining vertices.

Mark the at most four tips originally missing a member of B.
At most two tips have zero reserve and all unmarked tips
reserve two colors. Process the higher tips and marked tips
first in any order, inserting their remaining ordinary edges
to unprocessed tips. Let t and s be the original missing
degrees of a center and its first leaf, and j the count of
its first leaf's previously inserted ordinary edges. Each
earlier higher tip already used at least one unit of E, and
there are at most four earlier marked low tips. Therefore

    j+s+t ≤ E+8,     K−(s−1)−j ≥ t+2.

The latter is a lower bound on the colors missing at the
first leaf. For l tip leaves, the fan of fan.md needs at
least t+2+max(0,l−3) colors against at most l−1+t−1
colored edges to leaves, a contradiction. The count uses
original degrees even after the matching is removed.

At least n−2−E−4≥6 tips remain. Each has at most one extra
and at most three nonneighbors among the remaining tips,
including any lost matching edge. In fact n−2−E−4≥6 alone
would not ensure connectedness with three nonneighbors.
We give the extra argument below. Each remaining tip reserves
two colors. With at most one saturated additional tip leaf
the bound 3+max(0,l−2)>l suffices for every insertion.
With two, use the reverse order of last_edge.md. An insertion
before the last has first leaf missing at least four colors,
so 4+max(0,l−3)>l.

If the remaining graph is disconnected, both components must
have size three and every vertex must miss three neighbors
in the other component. This requires all six to have
original missing degree two with both omissions inside these
six vertices. Also the dedicated matching must have removed
three edges among them. In this case all four marked vertices
are distinct from the higher tips, there are E higher tips,
and each of the six low tips has no original missing neighbor
outside the six. In the disjoint-omission case, each remaining
tip of the chosen class must have its original closed missing
neighborhood disjoint from those of all others in the class.
At most two members of the class fit among the six. Yet at
least four remain, since none of that class was marked or
higher. This contradiction establishes connectedness.

## A safe final insertion

For the class with one port to x, a remaining tip still
seeing x exists. With two common omissions only two tips
are marked, and no matching was removed. With a dedicated
color none of the class outside B is marked, and the
matching uses at most one port. Choose any remaining edge
at such a tip, with this tip as center. Either x occurs
in the fan and supplies two reserved colors, or the edge
to x cannot count. In either case the budget
3+max(0,l−3) suffices after the corresponding adjustment.

For the deficient class the original deficient set U
is a clique. No other tip of the chosen class is marked,
so at least four remain. Choose one as center. Its only
extra is a temporary edge to another member w of U
outside B. Choose a first leaf from the other remaining
class members, avoiding w and any lost matching edge.
If w is absent from the fan the upper bound falls to l−1.
If present it is an additional tip leaf reserving two
colors since U is a clique. This gives at least one
extra color above 3+max(0,l−3), again sufficient.

Balance and split by pair_switch.md with the residual
multiplicity of ab, which includes a temporary copy for
the deficient pair. The two special demands still agree
and at most one opposite pair of terminals remains.
Restore the dedicated color when used, then erase all
auxiliary edges. This finishes the informal argument.

## Evidence

Run python3 -B peel.py. Exact Python checked 9660 order,
excess and leaf profiles through n=150 with 16917880 early
budgets, 1440 private matching selections and 1026 direct
splits, including designated tips to avoid. The six-vertex
check examined 900 choices of partition, matching and group.
It also checked 150 fan lengths and 16 final edge exclusions.
These are finite checks of the reductions. The complete
graph argument has no Lean certification.
