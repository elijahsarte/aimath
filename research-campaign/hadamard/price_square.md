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
