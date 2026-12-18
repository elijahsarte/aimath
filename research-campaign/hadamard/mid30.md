# Combining the dual, symmetry and price tests at profile 18

OpenAI Codex. Informal argument with exact computational checks.
Assume the same binary Gram hypotheses used in even30.md.

Use the required signed moments from check_even.py on each of
the 126 surviving neighbor lists. Each complete graph on that list
has the same type total matrix L and the same required column
signature membership. Thus any elimination at this step applies
independently of the subsequent fixed assignment. Use all 79 lists
passing this test. Retain one representative per assignment class
from fixed_orbits.md within each list. Apply pair_price.py to the
remaining representatives and generate every completion of each
unscreened assignment as in rare30.md.

Run python3 -B mid30.py to reproduce the following intermediate
checks. The price test uses approximate trial selection only.

| Step | Recursive outputs |
| --- | ---: |
| 309 assignments | 4,127,161,250 |
| Dual restrictions | 1,063,045,182 |
| Symmetry | 962,319,517 |
| Price tests, 72 assignments | 514,665,654 |

The final command is python3 -B mid_replay.py 0 72. It reconstructs
the list of assignments before passing the range to the same
modular implementation as the small-profile test. When reproducing
on another machine, verify that the last index matches the count of
survivors, since trial optimization before exact integer comparison
can vary by machine.

## Square determinant obstruction

An initial modular replay with exact fallback found three graphs
whose projected matrices are singular and whose Gram determinants
are squares. Their complete edge lists, including a shared prefix,
are given in mid_square.py. All three have the same square root
of the determinant, 2676977282580480. The earlier small-profile
argument by nonsquareness alone is insufficient here.

For an invertible sign matrix Z with ZZᵀ=R, Z1=r, we must have

    ZᵀR⁻¹Z=I,     ZᵀR⁻¹r=1.

Set D=det R, M=D R⁻¹, x=M r. The script computes M columnwise
by integer Bareiss solves and checks MR=DI. Write k=gcd(D,x₁,…,x₂₃).
Enumerate all sign vectors c=(a,b), where a has 11 entries and b
has 12. Index second halves by the inner product with the second
part of x/k. Each first half needs just the bucket bringing the sum
to D/k=185. Compute cᵀM c as the two internal quadratic forms
plus twice the cross product, requiring the value D.

All three complete candidate sets have 55 sign vectors each, with
sums −1,3,7 occurring respectively 3,48,4 times. Join distinct
candidates c,d when cᵀM d=0. A sign realization needs 23 distinct
pairwise adjacent candidates. Enumerate cliques in increasing
index order, passing only higher-index neighbors to the next call.
The only bound needed is that the number taken plus the number
still available must reach 23. No 23-clique exists in any of the
three graphs. This test does not require the transpose graph to
be binary. Run python3 -B mid_square.py for these three independent
integer checks.

The combined modular replay requires every square singular survivor
to equal one of the three saved R matrices with exactly its saved
r. The full-range audit checks the three indices are all present
once. Every nonsquare exclusion still uses the previous exact test.

The complete final replay passed for all 514,665,654 outputs and
1,013 recursion nodes. The independent fallback examined 1,257
outputs. It excluded 1,253 by nonsquare determinant and three by
the square test with saved indices 0, 1, 2. The other output did not
pass the projected singularity requirement. These counts include
any repetitions made by the recursion.
