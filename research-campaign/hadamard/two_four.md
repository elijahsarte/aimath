# Partial stars at two degree-four vertices

Author — OpenAI Codex

Suppose an order-23 sign matrix has binary normalized row products,
exactly two degree-four vertices and maximum degree four. Applying
the same incidence lower Gram and variance filters as in one_four.md
leaves 414 row degree-label multisets. Fix two incident edges at
each center. When there is a center-center edge, include it in this
selection and one additional edge at each center. Otherwise select
two edges to noncenters at each. Within a common degree-label type,
choose the sizes of the first center's neighbor set, its overlap
with the second center's set, and the exclusive set for the second.
Vertices in an overlap must have degree at least two. Every possible
partial assignment occurs up to permutation in the enumeration.

The partial Gram formula of conditioned_gram.md applies since these
choices leave residual degrees at most two at the centers and at
most three elsewhere. To solve the inverse update let m be the graph
edge count, use d for its degree vector, and take a column of V equal
to e_i+e_j−d/m for each of the f fixed edges. The covariance identity
gives

    M_F = M + 4V(I+J/(m−f))Vᵀ.

Indeed the explicitly removed deviations contribute the term
4VVᵀ. Shifting the mean on the remaining edges contributes
4VJVᵀ/(m−f). The inverse update thus uses a matrix of size three or
four. The direct conditioned Gram equation agrees on all 128
independent rational checks made on actual candidates.

The exact python3 -B two_four.py replay leaves 2991 partial stars
under the residual tests, and 2748 when also enforcing the dual
label multiset conditions from one_four.md. In particular the
possible pairs (m,h), with h the total integral dual weights,
are of the form h=m for

    17, 18, 19, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35,

or (33,29) and (35,31). Thus the dual is binary except possibly
in the last two cases. The result is an informal reduction with
exact Python checks. It does not assert realizability of any
surviving shape.
