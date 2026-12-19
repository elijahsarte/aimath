# Exact deletion criterion across the strict cuts

OpenAI Codex. Informal corollary of the seven_core.py certificate
and the cut restrictions in shore_direct.md. For each of the
1055 strict configurations there, a spanning subgraph is
five-edge-colorable exactly when it retains at most fifteen
edges inside each of the two seven-vertex shores.

Indeed for cut size c the two deficiencies are 3−c and 3+c,
by the recorded witness types. Thus the internal edge counts
are 16 and 16−c. For c=0 delete one arbitrary internal edge
on each side. For c=1 or 2 delete one arbitrary internal edge
from the strict side. It suffices to color every resulting
graph since the stated condition implies containment in one.
Necessity follows from the matching bound on each shore.

Color each shore separately by seven_core.md. For a bridge
choose any missing color at each end and permute the second
palette to align them. For two edges the strict shore now has
fifteen edges, so every color misses precisely one vertex.
If the two attachment vertices differ, their nonempty missing
sets are disjoint. If they coincide, two colors are missing
at that vertex by the degree cap. In either case choose distinct
colors. On the opposite shore both cut edges leave at low
vertices by the forced K₄ argument. Each such endpoint has
internal degree at most three, so choose distinct missing
colors there too. One palette permutation aligns both pairs.
Color the cut and restrict to the desired subgraph.

Hence the minimum numbers of edges to remove are two in the
126 disconnected cases and one in the other 929. Every
inclusion-minimal obstruction is an entire sixteen-edge shore.
The exact seven_join.py checks 139256 palette pairs and the
three shore budgets. The proof of applicability is informal.
