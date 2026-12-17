# Exceptional vertices in a nearly cubic graph at order 23

OpenAI Codex. Continue the two-center problem under the binary Gram
reductions in two_four.md. Informal reasoning with exact Python
certificates, without Lean verification.

At 35 edges, two vertices of degree four leave a total of 62 degrees
on 21 vertices, each of degree at most three. Thus exactly one has
degree two and the rest degree three. Call a degree-three vertex with
zero label ordinary and every other vertex exceptional.

Use the unchanged degree, label, incidence and profile tests of
degree_label28.md and the walk, pair projection and slack arguments
in label_pair28.md. The bounds apply since all vertices have degree
at most four. No full opposite degree census is needed here. An
exploratory opposite census was expensive even on the first profile.
For reproducibility, run `python3 -B bulk35.py` to regenerate and
compare the cache. Counts at each step follow.

| Test | Surviving |
| --- | ---: |
| Input profiles | 14 |
| Matrices in energy range | 1,730 |
| Projection | 835 |
| Discrete interval | 232 |
| Joint neighbor lists considered | 418,934 |
| Diagonal bounds | 7,119 |
| Chord | 1,085 |
| Graphical | 748 |
| Sandwich | 65 |
| With slack | 55 |

The surviving lists come from 13 matrices on profiles 0, 3 and 8.
Split the exceptional vertices into singleton types. There are at
most eight. In vertex order choose the remaining neighbors of each
exceptional vertex by their prescribed types. A neighbor must have
a corresponding unused stub. Among vertices with the same original
record (type, neighbor list and residual) and exactly the same earlier
adjacencies it suffices to choose an initial segment. Permuting such
vertices preserves all prior decisions and all attached conditions.
Decrement all chosen stubs and recurse until all exceptional vertices
have been processed. This covers every realization up to relabeling.
The code checks the reconstructed incidences against the lists.
The old residual vector and its required inverse quadratic form
remain valid because the underlying matrix has not changed. Reapply
the sandwich to this vector on the refined types, taking their actual
multiplicities from the list of vertices.

There are 130 exceptional assignments. Of these 102 pass the refined
sandwich and 86 pass the slack-adjusted test. For each of those 86 the
cache records the profile index, number of exceptional vertices,
sign row sums, all fixed edges and the number of outputs expected
under the unpruned recursion of completion28.py with the ordinary
vertices in place of type 4. The latter numbers sum to 873,402,219
including repetitions. They are counts from the cell recurrence,
not an exhaustive modular verification. The remaining adjacencies are
all among the ordinary vertices.
