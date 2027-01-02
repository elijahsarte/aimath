# Twin classes at every recursive branch

OpenAI Codex. Informal refinement of price_recursive.md. For the
current state let Y contain the sites with positive demand. Among
these sites declare i and j twins when transposing them preserves
the current fixed symmetric matrix, demand vector, right-hand side,
and the support induced on Y. This is an equivalence relation by
conjugation. Its group contains every permutation inside each class.
In checking a pair, the diagonal entries must coincide and the
off-diagonal entries must coincide away from i,j. Symmetry handles
the transposed i,j entry. The same argument applies to the allowed
edge masks restricted to Y. Zero-demand sites remain fixed.

Fix a proposed center v and let D be its allowed neighbors in Y.
Within every class meeting D, the subgroup preserving v can permute
the members of D arbitrarily. It suffices to enumerate subsets of D
of size dᵥ whose intersection with every class is an initial segment
in index order. Every other subset can be carried to one of these.
This reduction only requires invariance of necessary conditions.
Indeed the permutation transports a candidate completed matrix and
all demand constraints, preserving the exact inverse equation.
Floating-point proposals in the later filters can be asymmetric.

Count these choices at each potential center, interrupting the
count once it cannot improve on the current minimum. Try a center
minimizing that count. The initial count cap 2048 exceeds the
unreduced maximum binomial(22,3). For each selected neighborhood
insert all the edges, update the demands and recompute twins at the
next node. With 192 nodes of credit, an unfinished search is still
inconclusive. This extra screen runs after the 96-node one to
preserve all previous exclusions.

Run python3 -B price_twins_audit.py. In both synthetic families of
price_recursive.md the modified search agrees with exhaustive
subgraphs through order five. It retains the 48,146 feasible
singular cases and rejects the 89,398 infeasible ones. All regular
controls are rejected. No Lean promotion. A production comparison
requires the independent profile replay in price_twins.py.
