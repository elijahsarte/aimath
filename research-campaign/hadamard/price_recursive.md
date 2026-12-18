# Complete-star recursion with a necessary terminal congruence

OpenAI Codex. Informal reduction for the order-23 Gram instances.
Repeat the complete-star argument of price_branch.md inside each
surviving branch. Reuse the root support induced by the single-edge
tests. This preserves a superset of all possible neighbors. At every
step first check existence of a graph with the required degrees in
the support, then when the demand is positive apply the conditioned
and restricted-domain prices. All demand vectors remain subcubic,
and completing a star introduces no fixed edge among active sites.
The star argument therefore applies inductively.

At a complete graph with putative Gram matrix R, check

    det(23R−rrᵀ) ≡ 0 mod (2³¹−1).

Indeed a realization requires rᵀR⁻¹r=23, so R⁻¹r is in the kernel.
A division-free elimination updates the remaining symmetric block A
by xA−bbᵀ for pivot x and column b. If the original matrix has
order k, the determinant of the new block is the original determinant
times x^(k−2) for k≥2. Thus if every pivot is nonzero, including
the final scalar, the original determinant cannot vanish modulo
the modulus. Any zero pivot is inconclusive. With residues in
[0,P), P=2³¹−1, the expression uv+P²−st is positive and below 2⁶³.
This leaf test needs no floating point.

Explore at most 96 tree nodes per root. Credit exhaustion or width
above 24 gives no decision. A parent is rejected only when every
child has a certified rejection. In particular the budget cannot
turn a partial search into an exclusion.

Run python3 -B price_recursive_audit.py. For every support through
order five, pad its first block to five vertices with zero demands
and use r=0. In one test give diagonal 23 to every site, with
off-diagonal entries −1 or 3 within the first block and zero outside.
Every completion is strictly diagonally dominant. In another test
set the first five diagonal entries to 4−4dᵢ. The completed first
block then has zero row sums, so every graph with the required
degrees gives a singular matrix. Exact comparison with exhaustive
subgraph enumeration checks both tests and checks that credit was
sufficient. These are synthetic matrices for testing the branch
and determinant logic. Run python3 -B price_recursive.py for the
actual profile 14 matrices and pricing. No Lean claim.

The complete profile 14 replay with 96 nodes removed 83 further
representatives across 54 entire lists. This saves 123,373,782
recursive outputs. The surviving 3,767 representatives span 2,113
lists and 30,401,768,740 recursive outputs. Exact Python replay
via price_recursive_cross.py shows 40 of the new eliminations
were energy-compatible. The joint bound is now 1,913 lists.
