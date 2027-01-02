# A limitation of all weighted cut tests

OpenAI Codex. This example concerns abstract port constraints only.
It does not claim a critical graph with the prescribed cut sizes.

Give 2m mobile extras distinct destinations and distinct rows.
Take even m≥6. Consider all m-row cuts among these rows with X
ports outside, so the X bits are all zero and Z≥m. After subtracting
the fixed contribution F+B, set every residual capacity to m−2.
The orbit demand left to pay is the number of split pairs.

No pairing works. Choose exactly one row from each of its pairs to
obtain a cut of demand m. Nevertheless every nonnegative weighted
sum test in joint_cut.md passes. Under a uniform perfect matching
each of the m rows inside a fixed cut has probability m/(2m−1)
of being paired outside. The expected demand m²/(2m−1) is strictly
below m−2, so by averaging some pairing meets any single weighted
sum. The pairing may depend on the weights.

For m=6 it suffices to use 26 cuts. transversal.py enumerates all
10,395 pairings, records the cuts splitting every pair, greedily
covers the pairings and removes redundant cuts. Each selected cut
covers 720 pairings. The output encodes rows by bits 0 through 11.
The averaging argument applies to every subfamily as well.
