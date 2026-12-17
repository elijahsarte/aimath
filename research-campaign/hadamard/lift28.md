# Per-column sign-vector filter at 28 edges

OpenAI Codex. `lift28.py` takes the paired degree-three-tip
refinements from `collision.cross()`. For each pair it constructs
five row and column feature vectors, enumerates aggregated sign
vectors compatible with the first side, and checks every column on
the second side against its four exact moment tags and quadratic
inverse-Gram bound. The arithmetic uses the integer fraction-free
solver in `shape_four.py`.

Run `python3 -B -X utf8 research-campaign/hadamard/lift28.py`.
The replay exited 0. `collision.projected()` produced 28 projected
refinements, `collision.cross()` produced 54 transpose-compatible
pairs, and all 54 passed the per-column nonempty-choice test. Across
these pairs 504 columns were checked. There were 36,962 individually
admissible column sign vectors in total, with between 1 and 156
choices for any column. The program prints the choice count for every
column of every pair.

This test checks each column separately. It does not require the
chosen column vectors to assemble into one sign matrix satisfying all
row constraints simultaneously. Consequently the 54 survivors are
only necessary-condition candidates. The run excludes none of the
28-edge pairs and yields no Hadamard construction or nonexistence
proof. This is exact Python-stage evidence, with no Lean certification.

## Exact blockwise Gale–Ryser screen

`joint_column_blocks.py` strengthens the per-coordinate list by checking each
row-class/column-class rectangle as a bipartite (0/1) incidence matrix.
A sign-sum coordinate (z) on a class of size (s) corresponds to degree
((z+s)/2); therefore the candidate column and row margins in each block
must have equal sums and satisfy all exact Gale–Ryser inequalities. The
implementation enumerates every nondecreasing multiset of permitted degrees
for each side and checks all margin pairs of equal total.

The exact replay exited 0 on all 54 transpose-compatible pairs, checking
4,736 rectangles. Every block has at least one graphical pair of projected
margins; the largest margin-multiset domain was 364. Thus this safe
coordinatewise relaxation excludes no projected pair. It forgets which
coordinate choices came from the same candidate vector and does not assemble
one global sign matrix. Python exact only; no Lean theorem or existence claim.

## Two-sided aggregate block-total CSP

`joint_column_totals.py` combines the complete candidate vectors from both
orientations. For a column class of multiplicity `s`, it computes the exact
Minkowski sum of `s` independently admissible per-column vectors. The reverse
orientation gives the analogous possible row totals. A genuine sign matrix
must produce the same row-class/column-class block-total matrix when each
block is summed by columns or by rows. A depth-first CSP enforces this equality
and checks each completed row vector against the reverse sum domain. This is
a necessary condition; the independently chosen per-column vectors can still
fail to assemble into a sign matrix.

The replay covered all 54 pairs with explicit caps of 50,000 states and
2,000,000 transitions per sum-domain step. It found exact block-total
witnesses for pairs 0, 7, 41, 44, 45, 48, 49, 50, 51 and 52. The other 44
pairs hit a domain cap and remain unknown. No pair was exhaustively infeasible.
The search visited 87 CSP nodes after domain construction. Pair 0's witness
matrix is printed by the program; each of its row and column vectors is
asserted to belong to the independently computed exact sum domains. This
filter gives no exclusion, realization, determinant bound or Lean result.
