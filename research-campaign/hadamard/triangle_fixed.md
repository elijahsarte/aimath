# Excluding five triangles from profile 14

OpenAI Codex. Assume the retained list conditions of triangle_lists.md,
including nonempty opposite options, an order-23 sign realization with
the specified row sums, and the record determinant threshold. For
profile 14 the graph on that axis must have at least six triangles.

## Reduction to residual graphs

The triangle list check leaves 73 records allowing five triangles.
Enumerate the 143 assignments of fixed edges at exceptional vertices
by fixed30.py. Equal lists with equal incident edges fixed so far
may exchange positions. Only the fifteen ordinary degree-three vertices
can still need neighbors. Use W,T from price30.md and write F for
the list lower bound on four-cycles. The least eigenvalue of R is
at most that of W. If W−tI fails positive definiteness at an endpoint
where triangle_ray.py already requires more than five triangles for
F, reject this assignment. This leaves 54. Also count fixed four-cycles
and apply the list spectral bound again with this new lower bound.
Finally require

    rᵀW⁻¹r ≤ 23 ≤ rᵀT⁻¹r.

Here r is the specified sum vector and rᵀR⁻¹r=23 by the invertible
sign realization. The program checks positive pivots and the final
Schur complement sign of each bordered integer matrix by fraction-free
elimination. This leaves 32 assignments. For each row of the table
we verify that W−tI fails positive definiteness and F+1 cycles would
force more than five triangles using this t.

| P | t | F | Assignments |
|---:|---:|---:|---:|
|534|10.459|0|18|
|538|10.478|0|13|
|542|10.498|1|1|

## Completion with bounded cycle counts

Pick a vertex of smallest positive demand. Choose its remaining
neighbors in increasing order. Among candidates with equal current
neighborhoods any can be first, by swapping twins of equal demand
and original degree. Further members remain eligible. For each new
edge count current simple paths of length two and three between its
endpoints to obtain the increments in triangles and four-cycles.
Reject counts exceeding five and F respectively.

Here is the incidence estimate for pruning. Call a vertex active if it
still needs neighbors. Count at vertex v its remaining demand plus
the fixed edges there with at least one active endpoint that have
not yet appeared in a triangle. Write this count as k(v). Any fixed
edge used in an additional triangle must have at least one active
endpoint, since a different edge of that triangle is missing. At
each vertex, two incidences are needed per new triangle. Extra uses
of edges, including those in old triangles, cost at most

    2 Σ_e binom(number of final triangles on e, 2) ≤ 4F

incidences in total. Indeed each pair determines a four-cycle with
a specified diagonal, as in triangle34.md. Thus if t triangles are
already present, a necessary condition is

    3(5−t) ≤ Σ_v floor(k(v)/2) + 4F.

An early exploratory version counted only active neighbors. That
was insufficient when v itself was active and its neighbor was
saturated. The corrected implementation allows either endpoint.

The corrected search visits 4822593 recursion nodes and tests
99901 completions with five triangles. These counts can include
isomorphic graphs. For each complete Gram, test the determinant
modulo the primes of price_residues.cpp. A nonsquare modulo one
prime suffices since a sign realization would have square Gram
determinant. All 32 exceptions are nonsquares by direct integer
Bareiss elimination. This excludes five triangles.

Run python3 -B triangle_lists.py and python3 -B triangle_fixed.py.
Exact Python and C++ arithmetic, with an informal coverage proof.
Neither the list reduction nor the finite search is certified in Lean.

## Replay with the incidence test disabled

Run python3 -B triangle_audit.py. This compiles a temporary copy
without the incidence bound. It visits 277818380 nodes, reaching
the same 99901 five-triangle completions and 32 direct nonsquare
checks. This audit shares the assignment, symmetry, cycle counting
and determinant code. It tests the incidence pruning specifically.
