# Two signed subset tests on the remaining degree-five transposes

Author — OpenAI Codex

Work under the order-23 hypotheses of reverse27.md. Let A and B
be the row and column graphs, with degree vectors d and b, and let
R=ZZᵀ and C=ZᵀZ. Here u and v are minus one at even degrees and
zero at odd degrees. Put x=Zb and y=Zᵀd. Each neighbor-list
refinement fixes the four quantities (u,d,x,Rd) on the rows,
and (v,b,y,Cb) on the columns, since

    x = 23u + 9·1 + 4Au − d,
    Rd = 24d − 54·1 + 4Ad,

with the transposed formulas for y and Cb.

Instead of using only the unweighted residual bounds on the
column graph, use the actual diagonal bounds

    Σᵢ fᵢ²/(24+4bᵢ) ≤ δ ≤ Σᵢ fᵢ²/(24−4bᵢ).

The program computes each integer residual Nfᵢ directly by the
centered equation from audit27.py. Clearing the denominators leaves
a finite exact comparison on each neighbor-list refinement.

The five-entry key of dual27.md can then be checked between specific
row and column refinements. For a pair passing the key, check whether
every column has a possible sign vector with four signed dot
products against (1,u,d,x) equal to its required values

    (4v−1, b+v, y, Cb).

Indeed Zᵀx=Cb. Check also the transpose condition against (1,v,b,y),
with the required values (4u−1,d+u,x,Rd). Both use the subset
recurrence of pair25.py, selecting size 9 or 11 here. These tests
allow separate choices for the different rows or columns. Graph
realization and simultaneous sign choices require further checks.

Run python3 -B mutual27.py for the exact replay. The argument and
its numerical counts have no Lean certification.

## Exact replay and remaining gap

`python3 -B -X utf8 research-campaign/hadamard/mutual27.py`
completed with exit code 0 and retained 105 mutually compatible
row/column refinements. The profile `(2,2,7,11,0,1)` has 6,511
weighted refinements, 232 moment-key matches, 232 graphical cases,
68 isolate-clique cases, 68 forward and mutual subset cases, and
1,252 matched refinement pairs. The profile `(3,1,6,12,0,1)` has
2,971 weighted refinements, 124 key matches, 87 graphical cases,
37 isolate-clique cases, 37 forward and mutual subset cases, and
1,098 matched pairs.

These exact filters still test row and column sign-vector existence
separately. They do not produce a single sign matrix realizing the
paired choices, and the paired graph refinements need not have a
common realization. Thus 105 is a surviving necessary-condition
catalog, not a count of actual Hadamard matrices or a counterexample.
No Lean certification was added.
