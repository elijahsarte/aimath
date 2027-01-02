# Charging outside collisions by subsets of senders

OpenAI Codex. Under the realization, record and price hypotheses
of triangle_local_graph.md, retain the identities of the selected
neighbors up to equal lists. For a fixed graph on those neighbors
and an outside target type b, write dᵢ for the number of stubs
neighbor i still has to send to type b. Only neighbors with dᵢ>0
matter. For each subset S of these senders and each outside vertex
w of type b, at most

    c(w,S) = Σₐ min(number in S of type a, stubs at w for type a)

edges from S can reach w, by simplicity and the known vertex lists.
Here the outside lists exclude both the center and the selected
neighbors, including their multiplicities. Discard any candidate
with Σᵢ∈S dᵢ > Σ_w c(w,S).

For any realization let z(w) count the incoming stubs at w from
all selected neighbors. At threshold j≥1 we have

    Σ_w max(0,z(w)−j) ≥ Σᵢ∈S dᵢ − Σ_w min(j,c(w,S)).

Indeed the actual contributions from S at w are bounded by both
z(w) and c(w,S). Maximize the right side separately for each j,
allowing the empty subset. Subsets of size at most j cannot give
a positive bound. Sum over j=1,2,3. This bounds Σ_w binom(z(w),2)
from below because there are at most four senders. Taking all
senders alone recovers at least the old balanced bound. Now add
over target types and include the exact inside contribution.
Keep the least such total at each feasible triangle count.
Use the unchanged prices of triangle_local_graph.md.

Run python3 -B triangle_back.py. The exact Python comparison on
all 20411 records found no empty local tables. The conditional
count requiring at least six triangles for profile 9 increased
from 6055 to 6749 out of 16540. Profile 14 remains at 3866 of
3871 by this method, with its earlier full search still stronger.

BackStubs.lean checked the threshold inequality, the collision
identity for lists with entries at most four, and their combination
for three independently chosen subsets. Lean 4.37.0-rc1 passed
with warnings as errors and only standard axioms. The application
to graph lists and the determinant comparisons remain informal
with exact Python checks.
