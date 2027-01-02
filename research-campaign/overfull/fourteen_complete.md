# Conditional order-14 result for maximum degree five

OpenAI Codex. Under the critical-support, adjacency and profile
reductions used in R44 and the smaller-order and two-cut premises
in even_merge.md, the order-14 quintic search leaves no candidate
counterexample. This is a finite computational conclusion with
informal reductions. The census and the coloring arguments have
not been certified in Lean.

## Reconciliation

The 34 profiles split into 14 removed by even_merge.md and
20 direct profiles. Among the latter, 206 low graphs give 95
nonempty strata. Two profiles have no feasible stratum. Summing
the orbit counts for the rest gives 1,583,214,998. The sum of
labeled counts for the chosen low representatives is
23,786,063,335,934,200. Neither number counts all labeled graphs
of order 14. The Burnside action includes the automorphisms of
the low graph and permutations of the major vertices.

Run python3 -B even_merge.py and python3 -B fourteen_ledger.py.
The second reconstructs every census total and compares with
recorded counts. The older records are in progress.md, with
the last three profiles in four_ledger.py, six_ledger.py and
five_ledger.py. Those scripts also support checking execution
logs. For the final profile 34444 all seven strata passed
5,051 incidence blocks, 368,825,278 orbits, 4,070,485,152
configurations in sorted-column convention, 158 weighted strict
overfull outcomes and 3,263 fallback calls.

## Checking the stronger property

The census establishes counts only. For classification use the
original runs documented in progress.md, or replay them as follows
from this directory with python3 -B and assertions enabled.

* first_fourteen.py handles 3334444.
* fourteen_orbits.py with each of 333344, 33333, 2244, 244444
  checks their major graph orbits.
* refined_columns.py handles 44444444 and 3444444.
* prefix_orbits.py with each of 3333, 223, 2334, 23444, 333,
  334444, 4444, 33344, 3344, 444444, 34444 handles the rest.

For the orbit scripts the C++ verifier checks the proposed
colors independently at both endpoints. Failed proposals are
passed to Python for a checked coloring or an odd-set witness
with strictly more than five times the integer half-size in
internal edges. Each property is invariant under relabeling.
The exact labeled counts and the independent orbit census guard
against incomplete coverage. The older runs were reconciled by
counts in this checkpoint, without replaying every coloring.
