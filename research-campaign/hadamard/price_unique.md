# Unique spectral minimizers and their exclusion for sign Grams

OpenAI Codex. In each of the two graph classes in price_extend.md
the minimum least eigenvalue is attained by a unique graph up to
isomorphism. In both cases its Gram determinant is nonsquare.

Continue the same branching at the **upper** endpoint, retaining
every failure instead of stopping at the first. A branch may
return a failure for this check only if no demand remains. In
particular the code refuses to select a representative completion
of a residual cubic graph. Every symmetry reduction used only
permutations preserving degrees and fixed adjacency. Thus every
graph at or below the threshold is isomorphic to a returned leaf.
The two searches close 341 and 244 branches by strict positivity,
respectively, with exactly one full leaf remaining in each.
The explicit edge lists are printed by price_extend.py. The
unique leaf in each class is the minimizer because it meets the
upper endpoint and every other isomorphism class exceeds it.

Direct fraction-free elimination on the full matrices gives

| Profile | det R |
|---|---:|
| 9 | 7247736957531363390036482457600 |
| 14 | 7203657751369589901207011328000 |

Both fail the integer square test. Since R=HHᵀ for a square sign
matrix H implies det R=(det H)², every such realization has least
eigenvalue strictly greater than 9.672242 or 9.701082 respectively.
This excludes two graph classes without claiming new candidate
list eliminations. Run python3 -B price_unique.py. Exact Python
certificate, informal coverage argument, no Lean promotion.
