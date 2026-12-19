# Spectral bounds for realizable graphs after the square test

OpenAI Codex. Continue price_unique.md with the same graph classes.
For a square sign realization the least eigenvalue of R must
exceed 9.672500 for profile 9 and 9.701300 for profile 14.

Use the search of price_extend.md with a change only when the
residual graph is cubic on its active sites. Instead of trying
one completion, select any active site and enumerate its three
neighbors among all other active sites modulo permutations of
vertices of equal degree and identical fixed neighborhoods. The
same signature proof applies since all these sites are untouched
and interchangeable. Continue ordinary branching with the new
residual demands. Branches with insufficient possible neighbors
are empty. Each extension adds an edge, so the search terminates.

At each terminal failure recompute the degree multiset and the
determinant of the unscaled full Gram by fraction-free elimination.
A square sign realization requires the determinant to be a square.
At the two stated thresholds the replay retains 30 full leaves
per profile with 20 different determinants each, none square.
The leaves need not be pairwise nonisomorphic. The result applies
to full graphs under the binary Gram hypotheses, without asserting
a reduction in the number of admissible lists.

Run python3 -B price_square.py. The extension is optional in
price_extend.py and remains disabled for the earlier two replays.
Exact arithmetic in Python, informal coverage proof.

## Wider windows

With identical tests and larger thresholds the exact Python
enumeration gave the following counts. The leaves column counts
terminal graphs with multiplicity under the signature pruning.

| Profile | Threshold | Leaves | Distinct determinants | Squares |
|---|---:|---:|---:|---:|
| 9 | 9.675 | 20048 | 3615 | 0 |
| 14 | 9.704 | 2625 | 1000 | 0 |

Thus the same strict bounds hold at these increased thresholds.
The search completed before the output counts were pinned in
price_square_wide.py. Run python3 -B price_square_wide.py to
reproduce. The original price_square.py still requires 30 leaves
and 20 determinants at each original threshold.
