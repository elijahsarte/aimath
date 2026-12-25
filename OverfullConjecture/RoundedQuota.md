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

## Minimum simultaneous bases

For each matching M form F(M), the set of positive rows it misses.
A subfamily B preserves precisely the feasible matchings iff it meets
every nonempty F(M). Indeed, any missed failure set witnesses a false
positive for B, and every false positive supplies such a set. This works
for arbitrary natural row credits and demands.

In Basis.lean, detects_iff formalizes this equivalence. For a partial
selection, take any bad matching still passing the selection. By
extend_branch a completion with at most k+1 further rows exists iff
some row failed by that matching leaves a completion within k after
selection. The forward proof removes one occurrence from a successful
completion. The reverse proof appends it. extend_zero handles the base
case. forced_row gives a mandatory row for each singleton failure set.
Conversely, without that singleton, deleting just that row is safe since
every nonempty failure set still intersects the remaining family.

For example, take edges 02,03,12,13 and isolated vertex 4. At degree
two, the four triples on the cycle have demand one. The cycle vertex
set and the full set each have demand two. Either demand-two row forces
a perfect matching on the cycle, which hits all four triples. Every
row can therefore be deleted individually, yet deleting all six admits
the empty matching. The minimum basis has size one.

Run python basis_checks.py for all labeled simple graphs of maximum
degree k with 3k > n and no subset exceeding k times its half-size
rounded down. Rows have demand |E(S)| minus (k-1) floor(|S|/2) when
positive. The solver discards supersets of smaller failure sets and
memoizes the branching recurrence. An independent optimization check
enumerates all row subsets using the same matching data. The insufficient
subsets are exactly the downward closure of complements of nonempty
failure sets. The replay checks feasibility of the full system, both
retained families and optimality of the computed minimum.

| n | graphs | rows | retained by quota_checks.reduce_rows | minimum total | graphs improved | largest minimum | largest saving | unsafe parallel deletions (graphs) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 925 | 1795 | 1170 | 1005 | 140 | 2 | 4 | 80 |
| 6 | 30304 | 52982 | 31038 | 28706 | 1436 | 4 | 7 | 296 |

The last column counts graphs where keeping only mandatory rows fails.
The Lean results justify the abstract recurrence. The census is computational
and gives no general bound on basis size or residual edge colorability.
