# Closing the 27-edge case with two degree-four centers

OpenAI Codex. Informal argument with exact Python checks. Assume the
order-23 binary sign Gram reduction and earlier degree exclusions used
in two_four_low.py. Both graphs are binary in the surviving 27-edge
stratum. The row maximum degree is four, attained at exactly two
vertices. Use zero-based indices in full_stars(27). The earlier direct
replay excludes 0–3. The forcing and reverse enumeration of
reverse_star8.md exclude 4–9, 11 and 13–16.

## Condition one edge beyond the two complete stars

Stars 10, 12, 17, 18, 19 have degree counts (4,1,3,13,2) and standard
labels uᵢ=(dᵢ mod 2)−1. The only possible additional even-even edge
joins two of the three degree-two vertices. Add each of those three
pairs to the fixed edges F in conditioned_gram.md. For remaining
degrees d′ and edge count m′ form

    M = 24I − J + 4A_F − 4 diag(d′) + 4d′d′ᵀ/m′.

Then 0<M≤R by the prior conditioned Gram comparison. If r=4u−1,
the surplus rᵀM⁻¹r−23 must be nonnegative because rᵀR⁻¹r=23.
The exact values, identical for all three added pairs per star, are

| Star | Surplus |
| --- | ---: |
| 10 | −137120/2667963 |
| 12 | −2800/109681 |
| 17 | −78754/235977 |
| 18 | −100724/313087 |
| 19 | −144664/467307 |

Thus 10 and 12 have no even-even edge and are excluded by
reverse_star8.md. In 17–19 the only even-even edge joins the centers.
Each center has exactly three other neighbors of degree three.

## Compression using degree classes alone

Let D count vertices by degree and L count edges between degree classes,
doubling the diagonal. Enumerate all half-edge patterns in these classes
using the class size constraints including the within-class pair cap.
In 17–19 impose L₄=(0,0,0,6,2) and L₂₂=0. For stars 20–43 we have
D=(5,0,2,14,2), and impose no further star constraints. All these
stars have standard labels on both axes, with nine −1 and fourteen 0.
Use the compression bounds of dual27.md and the label and known-degree
tests from shape_five.py. In particular uᵀAu is the sum of all entries
of L between even classes. Enumerate the opposite profiles by dual_four.py
and take the minimum number of opposite isolates over the surviving
profiles for each L.

For each nonempty degree class enumerate multisets of neighbor lists
with its given total counts, using dual_walk27.lists. Use G=PᵀRP,
c=G⁻¹Pᵀr, f=RPc−r and δ=23−rᵀPc of joint_four.md, with P the
class indicator matrix. An empty class uses an extra diagonal 1
and zero right side. For 17–19 the residual f vanishes on both centers
because they have identical neighbor-degree lists and their residual
sum is zero. Consequently 12δ≤‖f‖²≤36δ as in reverse27.md. For
20–43 do not assume zero center residual. Instead apply

    Σ fᵢ²/(24+4dᵢ) ≤ δ ≤ Σ fᵢ²/(24−4dᵢ).

Both sums are computed as integers after clearing the squared
determinant denominator and the common multiple of all 24±4d.
The coarser partition can admit extra candidates but loses no graph.

Use the simple graph checks of walk_four.py and the isolate argument
of isolate27.md. Here the degree sum over an isolate's nine positives
is always 20 since Az=−1−u implies dᵀz=−23−Σu=−14.
Require an intersecting family with at least the computed minimum
number of masks. Realize them in one graph using all_masks27.py and
marked_graphs27.py. Enumerate all graph completions up to the proven
symmetries. Check every output twice, once by modular pivots for
23R−rrᵀ and once by exact fraction-free elimination on R. The integer
23 det(R)−rᵀadj(R)r is nonzero modulo 1009 on every output.

| Stars | L | Walks | Graphic | One mask | Clique | Markings | Graphs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 17–19 | 2 | 233 | 233 | 15 | 7 | 2 | 144 |
| 20–43 | 8 | 132 | 113 | 47 | 21 | 8 | 56 |

The first row requires two masks and the second three. Run
`python3 -B center_edge27.py` and `python3 -B five_isolates27.py`.
The first command also checks the 44-star catalog, profiles on the
remaining indices and the extra edge conditioning. This finishes
the stated two-center case under the preceding reductions. Other
edge counts and the unrestricted determinant question remain separate.
