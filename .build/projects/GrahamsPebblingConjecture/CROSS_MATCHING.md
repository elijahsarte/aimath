# Four matching edges suffice for base bounds

In the setting of TWO_CLIQUES.md the ordinary and odd base bounds at
order hold for every nonempty active cross graph of minimum degree
at least four. No size restriction or six-cycle is needed. Minimum
degree three suffices in the six-cycle-free case.

At a covered root use the two cross-neighbor lemma. At a distinguished
root, if there is a six-cycle and the minimum degree is at least four,
use the earlier partner argument. Otherwise assume there is no six-cycle
and the minimum degree is at least three. A longest simple path has at
least seven edges. Indeed if it had at most six, the neighbors of its
initial vertex could only be at positions 1,3,5. All three would
be required, forming a six-cycle.

Keep the first eight vertices of this path and both distinguished
vertices. The core contains four disjoint crossing edges covering the
eight active vertices. An omitted active vertex has at most two
neighbors on the path segment. Among three of the four positions of
one parity there would be two differing by four, creating a six-cycle
through the omitted vertex. Thus each omitted vertex has a remaining
cross neighbor. Every omitted vertex also has a retained neighbor
in its own clique.

cross_matching.py verifies the two distinguished-root base assertions
by symmetry and exact recursion for the two five-cliques joined by a
matching of size four. The 92378 ordinary and 167960 odd tests use
the minimal configurations of TWO_CLIQUES.md. Adding the other core
edges preserves these assertions. Apply exterior_transfer and
exterior_odd as in PartnerRules.lean with singleton first factor of
bound one. The product by that factor is canonically the original
graph, and the two exterior conditions just checked give reach and
BranchVia. This extends the base bounds to the whole graph.

There is a real obstruction to using a shorter bare matching. For
two four-cliques joined by a matching of size three, put five at
the opposite distinguished vertex and one at each of its three
clique neighbors. Only two pairs can leave the pile. To move twice
across one matching edge would take three arrivals there. Two distinct
crossings leave two singletons in the target clique, insufficient.
This eight-pebble configuration is unsolvable.

The new result gives Graham against any previously certified odd
partner at order. It does not assert that the bare matching is itself
a partner. The base tests are exact Python and the extension argument
here is informal.
