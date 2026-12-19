# Moving the spectral threshold without new determinant tests

OpenAI Codex. Retain the hypotheses and exact determinant checks
of price_residues.md. For profile 9 the least eigenvalue must
exceed 9.677015 and for profile 14 it must exceed 9.708098.

Replay the same recursion at the previous endpoints 9.677 and
9.708. At each node pruned by the positive definiteness of the
lower matrix minus the endpoint times the identity, check the
same matrix at a common tentative higher endpoint. If the latter
test fails, decrease this common endpoint by bisection to the last
passing millionth for this node. Verify both sides of this change
also by exact Bareiss elimination. Lowering the common endpoint
preserves all previously successful tests. All branches that were
formerly pruned are therefore still pruned at the final endpoint.

Every unpruned terminal subtree already has a full determinant
exclusion, independent of the threshold. The active cubic case
uses exactly the same tail factorization, since it depends only on
the fixed edges and the number of remaining cubic vertices. The
recursion and choice of representatives have not changed. Thus
the earlier exclusions apply throughout this interval. Counts
alone would not suffice if the branching rule had changed.

Run python3 -B price_interval.py following price_residues.py.
The 324 and 240 positive nodes respectively give the endpoints
above. Both replays recover the six fixed-part counts recorded
for their respective profiles. The next millionth loses a positive
test in each profile, without implying existence of a sign matrix.
Exact Python and C++ computations with informal coverage proof.
