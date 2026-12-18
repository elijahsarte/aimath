# Recovering a row of the central sign rectangle

OpenAI Codex. Informal necessary condition using exceptional masks
in both directions, with exact Python examples.

Fix a corner X, its forward ordinary columns, and one mask m of
the transpose fill, corresponding to ordinary row k in the original
matrix. Choose a tentative exceptional neighbor set N for k. On
the five exceptional columns, k has positive signs exactly where
the bit in m agrees with the corresponding positive label sign.
Call this set H. Since k has row sum 3 its remaining positive
entries form a subset U of the 18 ordinary columns of size 13−|H|.

For each exceptional row i let Pᵢ denote the columns whose signed
entry Xᵢⱼ is positive. The positive overlap of signed row i with
row k is fixed by their dot product and their row sums. Thus

    |U ∩ Pᵢ| = (23+3+4+3sᵢ+sᵢ(4[i∈N]−1))/4 − |H ∩ Pᵢ|.

Conversely these five equalities and the size condition enforce
the entire Gram row against the five exceptional vertices and its
row sum. Split the ordinary columns in two groups of nine and
pack the five intersection counts in base 32. Each digit of any
sum is at most 18, so exact complement lookup for each possible
subset size recovers every U. The sign assignment is not unique,
and separate feasible rows need not give a common completion.

Run python3 -B ordinary_audit.py for 64 direct sign-dot-product
comparisons, with 62 positive and two negative cases. The scan
python3 -B ordinary_row.py samples every hundredth paired fill of
each profile-14 corner family and all compatible mask weights and
exceptional subset sizes, omitting isolated exceptional neighbors.
These tests include hypothetical neighbor sets that might already
be excluded by other checks. It rejects 410 of 124,375 trials.
The scan python3 -B ordinary_bank.py takes every five hundredth
fill and reconstructs all solutions, cross-checking existence with
the first routine. Among 26,525 trials there are 188 empty sets,
four singleton sets and 3,981,321 solutions counted across trials.
No global profile count is reduced by these sample statistics.

## Full assignment comparison

Running python3 -B stub_exact.py 14 --ordinary additionally requires
an ordinary row solution relative to the actual chosen exceptional
neighbors, including unattached ordinary rows. This replay retained
3,441 lists, unchanged from the previous assignment count. It tests
each row independently inside one common forward and transpose fill.
