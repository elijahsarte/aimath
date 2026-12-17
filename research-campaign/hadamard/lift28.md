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
