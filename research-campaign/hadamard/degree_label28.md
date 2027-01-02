# Degree-label compression at 28 edges

OpenAI Codex. Informal reduction and exact Python enumeration under the
previous two-center assumptions. This test works before choosing the
neighbors of either center. Problems with many equivalent star shapes
can instead be screened at the level of degree and label.

Group the vertices by (d,u), with type sizes t. Enumerate all symmetric
type incidence matrices L, counting internal edges twice on the diagonal.
Use the energy bounds s≤qᵀEq≤5s from one_four.md. The two initial tests
from edge_energy.loss use lower bounds on the same energy. For each L
passing the energy window, project onto the type indicators as in
joint_four.md. Let N be the determinant of G, x the numerator of the
solution to Gc=Pᵀr and δ=23−rᵀPc. The residual f=RPc−r has zero sum
on each type. For vertex v in class i with neighbor-type list J,

    N f(v) = 24xᵢ − Σ tⱼxⱼ − N(4uᵢ−1) + 4 Σ_{j∈J} xⱼ.

The sum of the squares of these entries on a type of size t and degree d
is 16 times the variance sum of the t neighbor sums. Its maximum over
stub partitions is bounded by grouping consecutive sorted stubs, and
its minimum by Cauchy with integer rounding. Use opposite pairs in
degree two and exact values in degree one. This yields the preliminary
interval for N²δ via the diagonal inverse bounds of joint_four.md.

The next test retains discreteness. On each type enumerate all sorted
multisets of t neighbor lists with the required L counts and capacities.
For a sum H of squared scaled residuals on this type the allowable interval
contribution is [H/(24+4d), H/(24−4d)]. The global weighted comparison
requires at least one choice per type whose summed interval contains
N²δ. Clear all denominators by a common multiple. Build these intervals
one type at a time, dropping lower bounds above the target. For each
repeated lower bound only the largest upper bound matters, since it
dominates every other choice at the same lower bound regardless of
the remaining summands. This argument relaxes the requirement that
different types have jointly realizable neighbor lists. It is only
a necessary condition.

For a fast enumeration within each class, sort the positive neighboring
type indices by their required stub counts, using index order to break
ties. Form prospective lists sorted in that order with repetition,
enforcing simple-graph caps. Generate a nondecreasing sequence of lists.
The next list must begin with the least remaining stub type in this
order, since otherwise that type can never occur in any later list.
This reduces search without identifying vertices across different classes.

The exact replay `python3 -B degree_label28.py` yields 16 profiles
after the earlier degree, incidence and dual-label constraints. Of
1,808 energy-compatible matrices, 754 pass projection and 306 pass
the discrete interval comparison. The nonzero groups in input order are

| Index | Energy | Projection | Discrete |
| --- | ---: | ---: | ---: |
| 0 | 30 | 24 | 7 |
| 1 | 34 | 19 | 0 |
| 2 | 1 | 1 | 0 |
| 6 | 4 | 4 | 0 |
| 11 | 211 | 178 | 35 |
| 12 | 17 | 17 | 6 |
| 13 | 1354 | 449 | 220 |
| 15 | 157 | 62 | 38 |

All other indices have zero energy-compatible matrices. No graph
realization or determinant conclusion follows from survival.
