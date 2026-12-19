# Reopening spectral subtrees after determinant exclusions

OpenAI Codex. Under the binary Gram and sign realization assumptions
of price_residues.md the strict least eigenvalue bounds rise to
9.680 for profile 9 and 9.715 for profile 14.

Replay the baseline recursion at 9.677 and 9.708 respectively.
As in price_interval.md, use the earlier exact nonsquare tests
on the identical baseline terminal branches. Save the original
degree vector and fixed edges at each node cut off by strict
positive definiteness. These data suffice because the recursion
uses no information about ancestors for branching or pruning.
The original vector is exactly the residual degrees plus the
fixed incidences.

At a larger threshold apply the recursion to each saved node,
collecting the new positive cutoffs. Include a saved node itself
when it still passes. At every new terminal perform the modular
witness test for full graphs and fall back to exact determinants.
Use the exact cubic factor enumeration of price_tail.md whenever
a cubic remainder is present. No square survives. By induction,
at each stage a possible realization must lie below one of the
current cutoffs in the recursion tree up to relabeling. It
therefore has least eigenvalue strictly above that stage's
threshold. This uses disjoint branches of the search tree,
without assuming disjoint isomorphism classes.

Run python3 -B price_reopen.py after price_residues.py.
The new terminal counts are in order of residual cubic sizes
0, 2, 4, 6, 8. Direct counts refer to size zero only.

| Profile | Threshold | Cutoffs | New terminals | Direct |
|---|---:|---:|---|---:|
| 9 | 9.680 | 1175 | 3723,348,37,6,2 | 0 |
| 14 | 9.710 | 252 | 3378,304,33,5,1 | 12 |
| 14 | 9.715 | 281 | 0,0,0,0,0 | 0 |

Exact Python and C++ arithmetic, informal coverage proof.
This constrains realizations without excluding a complete
degree profile or determining the maximum determinant.

## Higher profile 14 endpoint

Run python3 -B price_reopen_high.py. Jump directly from 9.708
to 9.715, obtaining the same new terminal counts as the first
two profile 14 stages combined. Then extend as follows.

| Threshold | Cutoffs | New terminals | Direct |
|---:|---:|---|---:|
| 9.720 | 297 | 0,0,0,0,0 | 0 |
| 9.725 | 337 | 3103,275,29,4,1 | 6 |
| 9.730 | 377 | 276,29,4,1,0 | 0 |

No square survives in any newly opened branch. This raises the
conditional strict bound to 9.730 for profile 14.

## Additional profile 9 cutoffs

Run python3 -B price_reopen_nine.py. Starting with the original
two stages, reopen all 1175 cutoffs at the next threshold.
The same exact recursion gives the following counts.

| Threshold | Cutoffs | New terminals | Direct |
|---:|---:|---|---:|
| 9.685 | 328 | 2758,231,25,3,0 | 0 |
| 9.690 | 336 | 0,0,0,0,0 | 0 |
| 9.695 | 348 | 29,4,1,0,0 | 0 |

The cutoff count can decrease because a previously positive
subtree may now be excluded in full by determinant tests.
The conditional strict floor for profile 9 is therefore 9.695.

The second run of price_reopen_nine.py jumps from the baseline
to 9.695, with the same 348 cutoffs and summed terminal counts.
At 9.710 the remainder of size ten reappears and is tested
using all 21 distinct cubic factors.

| Threshold | Cutoffs | New terminals through size ten | Direct |
|---:|---:|---|---:|
| 9.700 | 2156 | 2211,202,23,4,1,0 | 0 |
| 9.710 | 417 | 38427,2897,251,25,3,1 | 8 |
| 9.720 | 478 | 9005,792,82,11,3,0 | 0 |

All tests passed, raising the conditional strict floor to 9.720.
