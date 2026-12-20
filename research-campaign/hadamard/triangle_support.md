# Testing the endpoints of a triangle before pricing it

OpenAI Codex. Informal strengthening of triangle_incidence.md.
Use the same record, realization and neighbor-list hypotheses.
For three types a,b,c let H(a,b,c) be the set of vertices of
type a listing distinct stubs of types b and c. If b=c require
two copies. These are sets of vertex indices, even when
multiple vertices have identical lists.

At a vertex v of type a consider a pair of its stubs with
endpoint types b,c. If this pair closes to a triangle then
the two endpoints must be distinct representatives from

    H(b,a,c) minus v,    H(c,a,b) minus v.

Both sets must be nonempty with union of size at least two.
This remains necessary when types coincide. Count one for
each unordered pair of stubs satisfying this test and sum
at v to obtain M. In any simple realization every triangle
through v uses a different pair of stubs, hence t≤M.
Allowing unrelated choices of the endpoints for different
pairs can only enlarge the bound.

In the vertex price of triangle_incidence.md maximize over
integers from zero to min(M,floor((h−d)/2)). Each earlier
price remains feasible with a possibly smaller objective.
The positive grid of triangle prices, four-cycle prices
and rank-one allowance are unchanged. For fixed four-cycle
price the bound is still convex in the triangle price,
so the grid minimum cannot increase. This is a per-list
improvement even when the optimal price changes.

Run python3 -B triangle_support.py. Exact Python covered
16540 records in profile 9 and 3871 in profile 14. The
conditional counts forcing at least six triangles are
5462 and 3866 respectively. The former increases by 486.
The latter retains the more complete result of the prior
separate search. No Lean graph claim.
