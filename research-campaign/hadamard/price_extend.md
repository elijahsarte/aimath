# Minimum eigenvalues for two complete degree profiles

OpenAI Codex. For each profile let λ be the minimum, over all
simple graphs on 23 vertices with those degrees, of the least
eigenvalue of R=24I−J+4A. The degree counts in ascending order
from zero through four give the following enclosures.

| Profile | Counts | Strict lower bound | Upper bound |
|---|---|---:|---:|
| 9 | 0,4,3,14,2 | 9.672241 | 9.672242 |
| 14 | 1,3,2,15,2 | 9.701081 | 9.701082 |

The earlier price_hubs.md bounds also apply to partial matrices.
These sharper constants apply to full graphs and can be used for
the inverse error of R. Substitution into earlier bounds on a
partial matrix T would require a separate argument. The witnesses
need not admit sign-matrix realizations.

## Coverage certificate

Start with each hub pattern of price_hubs.md. After fixing a
simple edge set F with residual degrees d and m edges outstanding,
use the conditioned_gram.md lower bound

    T = 24I−J+4A_F−4 diag(d)+4ddᵀ/m.

For m=0 use R itself. Test positive definiteness of T−tI/10⁶
by fraction-free elimination on its integer multiple by
10⁶ max(1,m). Each pivot is the next leading principal minor.
The recurrence replaces entry ij by (pivot times ij minus ik
times jk) divided by the preceding pivot. This is the determinant
identity for bordered minors. All divisions are checked exact.
A positive test certifies all completions by residual variance.

Otherwise select a vertex with one or two outstanding edges,
preferring lower original degree, and enumerate all sets of its
remaining neighbors. Sites with equal original degree and equal
fixed neighborhoods are interchangeable under a permutation
fixing all other vertices. Thus it suffices to retain the first
choice for each multiset of these signatures. Even when the
branching vertex has twins the permutations can fix it. Every
branch fixes at least one edge. An empty choice family cannot
have a completion.

If only untouched cubic sites remain, fewer than four nonzero
demands are impossible. For an even number at least four a cycle
plus the opposite matching realizes the degree list. The code
would require a direct nonpositive-definiteness check on this
completion before using it as a counterexample. No such shortcut
is needed to infer the lower bounds from failing tests.

Run python3 -B price_extend.py. At the lower endpoints 309/315
and 187/195 patterns pass immediately. The remaining patterns
are covered by 30 and 56 positive descendants respectively.
At each upper endpoint the program prints a full graph and
checks its simple edges, degrees, and both spectral comparisons.
The matrix calculations and enumeration are exact Python.
The coverage proof is informal. No Lean certification is claimed.
