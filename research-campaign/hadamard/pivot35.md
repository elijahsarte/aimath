# Rank-one updates for two-sided completion tests

OpenAI Codex. An independent partial check of bulk35.md, using Python
integers only. Under the same hypotheses let A include just the fixed
edges and put

    B = [23(24I−J+4A)−rrᵀ]/4.

For residual degrees d and m=Σdᵢ/2 positive consider

    T = B−23 diag(d)+23 ddᵀ/m,       W = B+23 diag(d).

The final H satisfies T ≤ H ≤ W by the centered incidence inequality
of conditioned_gram.md and the ordinary graph Laplacian. The final H
must be singular positive semidefinite. The lower bound T is a positive
multiple of a positive definite matrix minus a rank-one matrix by the
same conditioning argument. Thus a strictly positive determinant for
T forces it to be positive definite, excluding every completion.
A negative determinant for W also excludes every completion. At m=1
the last edge is forced if any completion exists and T=H.

For a new edge ij set a=eᵢ+eⱼ−d/m and b=eᵢ−eⱼ. For m>1, direct
substitution gives

    T′ = T + 23m aaᵀ/(m−1),       W′ = W − 23 bbᵀ.

Store D=m det T and Q=D T⁻¹. Both are integral since a minor of T has
at most one power of 1/m in the denominator by multilinearity. Also
Qd/m is integral. Indeed the product of adj(T) and d consists of
determinants with one column replaced by d. The other rank-one terms
in those determinants are multiples of this same column and vanish.
By the matrix determinant lemma and rank-one inverse formula,

    D′ = (m−1)D/m + 23 aᵀQa,
    Q′ = (D′Q−23(Qa)(Qa)ᵀ)/D.

For W store F=det W, V=F W⁻¹ with updates

    F′ = F−23 bᵀVb,     V′ = (F′V+23(Vb)(Vb)ᵀ)/F.

These formulas need only the blocks on unfilled vertices because
all subsequent update vectors are supported there. Recompute the
initial matrices and compare a complete first update independently
on each of the 86 cases. Any unhandled zero determinant stops the
recursion by assertion.

For every available pair, compute both proposed determinants. If the
lower determinant is positive or the upper negative, the edge cannot
occur. Choose a low-degree vertex and enumerate its allowed neighbor
sets up to permutations of vertices with identical fixed adjacency.
Discard a choice as soon as any successive update excludes it. The
new cells split the previous ones according to the fixed neighbors.
This test can be much faster than listing all graphs. It can also be
slow when neither bound is tight. In particular the run on index 39
was interrupted after more than 500,000 recursive nodes, so the
default replay covers just indices 0 through 38.

The exact `python3 -B pivot35.py` replay passed all 86 first-update
checks and excluded the first 39 assignments in 65,634 recursive
nodes. This is an informal derivation with exact Python tests.
