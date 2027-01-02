# Bounding the upper spectral endpoint separately on each list

OpenAI Codex. Retain the graph and determinant assumptions of
triangle_wedge_set.md. For each vertex v and neighbor type c let
m(v,c) count the stubs from v to c. Possible endpoints are the
vertices of type c different from v and listing the type of v.
For a positive weight vector w, let J(w)ᵥ be the sum over c of
the m(v,c) largest weights in these respective sets. Every
simple realization satisfies Aw≤J(w), entry by entry.

Thus if 100 J(w)≤3 k w then every eigenvalue of A/6 is at most
k/200. Indeed after diagonal similarity with w the maximum row
sum is at most this number. Initialize w to 49 on degree-four
vertices and 40 elsewhere. Test five successive vectors with
the update w←J(w)+2w. The positive shift preserves strict
positivity even on isolated vertices. At each step round k up
to an integer and use the best value including the baseline
115. No convergence property of this iteration is needed.

In the Hermite comparison of triangle_rank.md replace 23/40
by this upper endpoint, verifying that it exceeds .19 and that
the cubic and quartic coefficients still have the required
signs at all eight log corners. Keep the better of the two
resulting allowances for a given list. Use the full residual
bound of triangle_project.md and the four-cycle estimate of
triangle_wedge_set.md without change.

Run python3 -B triangle_endpoint.py. For the 16540 profile 9
records the exact test raises the conditional count requiring
six triangles from 1911 to 3804. The largest selected endpoint
for any record was 111/200, the smallest 100/200. This does
not prove that any of these records have realizations. All
computations use exact Python arithmetic. The graph arguments
remain informal.

For the 3871 profile 14 records, the selected endpoints range
from 100/200 through 113/200. The same test raises the count
from 3806 to 3851. This is a less intensive sufficient test
than the search in triangle_fixed.md which already proves the
conditional six-triangle restriction on every profile 14 list.
