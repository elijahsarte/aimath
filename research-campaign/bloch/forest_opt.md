# Exact optimization of local disk choices on a sparse graph

OpenAI Codex. The old closure computation priced a tile by its
incircle credit when no selected edge touched it, otherwise zero.
With the additional gap supports and vertex-ray disks a tile instead
has a value for each subset of its incident edges. Permit completely
arbitrary values of this kind. For a simple graph with edge scores
a_e and local scores b_v on subsets of neighbors, choose S to maximize

    Σ_{e∈S} a_e + Σ_v b_v({u : uv∈S}).

The graph from the eligible edge images has 528 edges on 828 incident
vertices, split into 304 components. Thus only four edges beyond a
spanning forest remain, even though the largest component has 177
vertices. Active tiles outside this graph can be added as isolated
vertices with their fixed empty-set scores.

Choose a spanning tree in each component. Condition explicitly on
each subset of its non-tree edges. Traverse the tree from leaves
to root. At vertex v keep two scores, according as the parent edge
is absent or present. Try every set of child edges. The local score
uses those edges, the parent bit, and the already fixed chord bits.
Add the best compatible child scores and the scores of chosen child
edges. Do not charge the parent edge until the parent is processed.
After conditioning, no edge links distinct child subproblems, so this
recurrence is exact by induction. At the root add the chord scores,
maximize over the conditioned subsets and sum over components.
Backtrack an actual selection and sum its credits directly.

The graph has maximum degree three. The tree transitions therefore
have bounded size, and at most sixteen choices of the chord bits
are needed in a component. The calculation uses integer scores and
does not rely on approximate comparisons. The reported lower bound
needs only a feasible selected family and its direct sum. The
optimality argument is for this discrete price table alone.

Run python3 -B forest_opt.py. It checks the graph counts and compares
the recurrence to full enumeration on 128 seeded small instances,
including negative rewards, isolated vertices and nonlinear local
scores. This is an exact Python regression, with informal proof.
