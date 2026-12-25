# Rounding matching quota implications

For sources with integer multiplicities let F be their summed edge
credit and Q their summed demand. Write t for target credit and q for
target demand. For a positive integer d define P(S) as the maximum
weight of a matching on S with edge weights F(e) - d t(e).
Stopping gives zero. Otherwise choose an edge and recurse after
deleting both endpoints. Thus P(S) dominates every one-step choice.

In RoundedQuota.lean, potential_bound telescopes this inequality along
a Packing. Any nonnegative upper potential satisfying the steps works.
By rounded_transfer, a packing meeting the sources cannot miss the
target if

    P(V) + d (q - 1) < Q.

Indeed a miss gives total target credit at most q - 1. The Lean result
uses vertex lists and assumes the step inequality. The Python bitmask
recurrence implements it on duplicate-free subsets of the input graph.

## A strict gain with unit demands

On vertices 0 through 5 take edges 01, 04, 05, 13, 15, 23, 24.
Let A, B, T omit respectively vertex 4, 3, 2 from the full set.
All three have five internal edges and demand one at maximum degree
three. For any nonnegative integer source weights x,y the unscaled
bound requires P(V) < x+y. Edge 23 alone forces y positive and 24
alone forces x positive. To see why larger weights cannot help,
the matching {01,23} gives 2x+y-1, already at least x+y.

With both weights one and d = 2, the only positive edges are 23
and 24, both worth one. They share vertex 2, so P(V) = 1 < 2.
More generally shared_vertex_transfer uses a vertex price of total
cost at most one to pay all excess above twice the target credit.

## Exhaustive replay

Run python rounded_quota_checks.py. Enumerate labeled simple graphs
with 3k > n at maximum degree k and no subset exceeding k times half
its size rounded down. For every positive target and unordered pair
of other positive rows, test implication directly on all matchings.
Try source weights 0 through 2, excluding the zero pair, first with
d = 1 then d = 2. Check each scaled gain independently by recurrence.

| n | queries | true | proved at d = 1 | additional at d = 2 |
|---|---:|---:|---:|---:|
| 5 | 6600 | 3300 | 3300 | 0 |
| 6 | 404820 | 178110 | 177750 | 360 |

All 360 gains satisfy the shared vertex criterion. These counts concern
individual implications, not simultaneous row deletion. Completeness
at larger orders and existence of a feasible matching remain open here.
