# The cubic remainder at 30 edges

OpenAI Codex. Under the same hypotheses as even32.md, consider instead
30 edges. These are exact finite reductions and informal proofs.
No exclusion of the entire case is claimed.

The command `python3 -B walk_even.py 30` checks the cache by a complete
regeneration. There are 21 profiles, 2,719 energy-compatible matrices,
1,405 passing the coarse projection, 82,264 joint choices surviving
the diagonal and graphical tests, 68,695 after the walk estimates,
25,501 after both pair projections and 20,687 after the slack bounds.
The latter lists occur on 253 matrices.

Running `python3 -B check_even.py` applies the opposite-axis tests
of label_pair28.md to these lists with 30 in place of 28. At 30 the
known subcubic and one-center exclusions apply on the opposite axis.
The candidate sets shrink to 20,528 lists, excluding profile 20.
All have wedge upper bound at least two, so the simple triangle
threshold for record volume fails to distinguish them further.

## Counting completions independently of dual restrictions

Use `python3 -B fixed30.py`. Every surviving profile has one large
type comprising degree-three vertices with label one. Call these
ordinary and all remaining vertices exceptional. Visit exceptional
vertices in order, using the argument of bulk35.md to assign every
edge except those between ordinary vertices. In detail, when choosing
neighbors of a given type we can always choose the earliest available
vertices in each subclass with identical starting lists and identical
already fixed neighborhoods. Any permutation of this subclass
preserves the fixed graph, all remaining demands and the labels.
After this step split the ordinary vertices by their fixed neighbor
sets and use the earlier cell count from completion28.py. This count
includes repetitions. It measures the size of the unpruned recursion.

| Profile | Lists | After dual tests | Assignments before dual tests | Outputs before dual tests |
| --- | ---: | ---: | ---: | ---: |
| 9 | 16565 | 16540 | 131101 | 111323268253 |
| 14 | 3931 | 3871 | 17279 | 80505445441 |
| 15 | 42 | 36 | 82 | 61545057 |
| 18 | 126 | 79 | 309 | 4127161250 |
| 19 | 17 | 2 | 28 | 144377934 |
| 20 | 6 | 0 | 7 | 54161120 |
| Total | 20687 | 20528 | 148806 | 196215959055 |

The 196 billion recursive outputs were counted without listing them.
A full modular search on these inputs would be expensive.
