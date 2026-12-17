# Fractional covers by a clique

OpenAI Codex. Informal graph application. Let G be a finite simple
graph of order n with a clique of size a. Assume every vertex outside
has at least t neighbors in the clique, where 6≤t≤a. Edges outside
the clique are arbitrary. If

    3a−2t < t (floor(t/2)+1),

then G and its Boolean prism have pebbling numbers n and 2n.

**Base.** After deleting at most t−1 vertices the surviving clique
connects all remaining vertices. If order mass fails, robust_pairs
from Pooling.lean therefore gives at least floor(t/2)+1 disjoint pairs.
Fix a root. Use the clique vertices other than the root as centers.
If the root belongs to the clique, all a−1 centers have distance one.
Otherwise at least t have distance one and the others have distance
two. Thus the sum of center budgets 2^distance−1 is at most 3a−2t.
Each pair at a nonneighbor of the root can supply one pebble at any
of at least t centers by a single move or by keeping a pebble at its
current site. A pair at a neighbor solves directly. Counting potential
contributions to all centers gives more than the total budget. Pool
at a single overfull center and follow its shortest path. We use
the integral pair count before multiplying by t to preserve rounding.

**Prism.** Apply the finite two-delivery test of FiberRemainders.lean.
A test configuration with h empty sites has mass n+h+2. If the root
is occupied it can reserve one and still has n available. Otherwise
the number of pairs is exactly h+1, since nonzero stacks are odd.

For h≥t, use the same counting argument. A successful center needs
at most four pairs, so at most eight pebbles suffice. The untouched
mass is at least n+h−6≥n. These pairs can be selected independently
even if several start at one vertex.

For h<t, delete the h−1 empty nonroot vertices. At least two vertices
remain in the clique and each surviving outside site has at least
two surviving neighbors in it. Choose two pairs. If either starts
at a root neighbor, its price is two, leaving n. Otherwise choose
paths as follows. A source in the clique uses itself as entry.
An outside source can choose at least two entries. Choose distinct
entries, allowing coincidence only for a repeated source inside the
clique. If the root is outside, choose two distinct exits among its
surviving clique neighbors. Use any entries already in that set as
their own exits and assign the other exits avoiding all entries
that are not themselves exits. For a repeated clique source, it is
not an exit since it is not a neighbor of the root. If the root is
in the clique, end each path directly at it. These paths intersect
only at the root and possibly a common source. Their interiors are
occupied, so they deliver twice by two_paths_produce_pair. This proves
the upper bounds. One pebble on every site except the root gives the
matching lower bounds.

For t=8 the comparison allows a=18 and arbitrary repetitions of
all 43,758 eight-subsets as neighborhoods. The complete family has
45 disjoint neighborhoods relative to each satellite root. The
comparison accounts for all center budgets,
even though any one may be selected after the stock is known.
The Python script core_prices.py checks the scalar cutoff for t=6
through 1000 and the symmetric full families for t=6 through 9.
The family proof and the application of the graph hypotheses are
informal. The code does not enumerate pebbling configurations.
