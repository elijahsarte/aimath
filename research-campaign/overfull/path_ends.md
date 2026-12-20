# Using one end of the missing path

OpenAI Codex. Informal theorem. For even n≥20 and k=n−1,
suppose n tips are simple among themselves and all repeated
edges meet the apex. Under degree and odd-set bounds a
k-edge-coloring exists if the whole set is tight, with
kn/2 edges. The conclusion also holds with fewer than k
missing tip pairs and at most kn/2 edges.

By leaf_families.md, periodic.md and the earlier reductions,
the only remaining tight case has F=k missing pairs forming
a path plus cycles. The two path ends have opposite assignments
to x,y in the regular completion. Each internal vertex has
two special edges. The special vertices have no edge between
them and each has degree k.

## Picking two tips to split

Use two tips B so that their demands toward the other
vertices differ by one at exactly two vertices and coincide
everywhere else, or coincide everywhere. Such a pair can
always be split after a balanced core coloring, by the
trail argument in pair_switch.md. The local pairs account
for all coincident demand, and any two terminals have
opposite signs.

* For a path with just two vertices, take them. The two
  special vertices account for the differences.
* For a longer path, if an end and its neighbor have a
  common special neighbor, take this pair. There is one
  difference at a special vertex and one at the next tip.
  This always works on a three-vertex path since the
  terminal special assignments are opposite.
* Otherwise start at the end assigned to x. Its neighbor
  has both edges to y. If the third tip also has both
  edges to y take the second and third. They differ only
  at their remaining missing neighbors. Otherwise take
  the first and third. They both miss the second, and
  differ by one at a special vertex and at the fourth tip.

## Coloring the core

Every remaining tip i has Dᵢ=0,1 or 2 missing edges to B.
At most two have Dᵢ>0, and at most one has Dᵢ=2. Thus
all but at most one tip reserve at least one free color
and the other tips reserve two. Color the special edges
by bipartite edge coloring.

First insert all ordinary edges incident to tips with Dᵢ>0,
one center at a time. At each insertion the first fan leaf,
an unprocessed tip, has at most two special edges and one
ordinary edge already colored. The k−3 or more missing
colors there and all but at most one additional tip leaf
missing at least one color contradict the fan bound l+1
for l tip leaves. Here and below each center has at most
two special edges and at most l−1 colored edges to tip
leaves. The fan argument is that of fan.md.

All later first leaves miss at least three colors including
the edge to insert. If no Dᵢ=2 this suffices as in
two_leaves.md. Otherwise the two removed tips have a common
special neighbor x (after interchanging labels if necessary),
so x reserves at least two colors. At any center with an x
edge the fan contradiction still holds. If x occurs as a
leaf it adds at least two missing colors, and otherwise
at most one special edge counts toward the upper bound.
A center with just one special edge always works as well.

Among unprocessed tips, at least three have an x edge.
Indeed x originally has k edges and at most eight meet B
or an already processed tip. The others touch distinct
tips at most twice each. First insert all remaining edges
with neither endpoint incident to x. Either endpoint has
a later edge to one of the three tips, missing at most
two tip pairs in total. Thus the first leaf misses at least
four colors, enough with the one possible saturated leaf.
Finally insert the other edges centered at a tip seeing x.
This proves the tight case.

## Fewer missing pairs

When F<k raise the port count to F within the tip capacities.
If there is a universal tip use minus_one.md or minus_buffer.md.
Otherwise there are at least four leaves by degree sum.
Apply two_leaves.md or leaf_families.md. These proofs only
use odd-set inequalities beyond degree and total capacity in
the exceptional insertion with F=k. No such insertion arises
here. Restrict to the original ports. The case F≥k with
fewer than k ports still needs a completion argument.

Run python3 -B path_ends.py. For even n from 20 through 40
the exact audit covers 7271 path windows, of which 539 have a
tip missing both members of B. It tests both special and all
ordinary incidence differences and 1485 fan budgets. Off-window
assignments enter only through the available total capacity.
These finite tests leave the general graph proof informal.
