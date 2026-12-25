# Odd-set prices for matching deletion

For a graph of maximum degree k write I(S,e) for edge containment and
q(S) = max(0, |E(S)| - (k-1) floor(|S|/2)). A matching must hit S at
least q(S) times internally to preserve its density bound after deletion.

## Transfer rule

Take retained rows A, target T, nonnegative integer vertex prices p and
a list B of sets. Check on each edge uv that

    sum_{S in A} I(S,uv) <= I(T,uv) + p(u) + p(v) + sum_{D in B} I(D,uv)

and require

    q(T) + sum_v p(v) + sum_{D in B} floor(|D|/2) <= sum_{S in A} q(S).

Summing over the matching spends each vertex price at most once.
Each D pays at most half its vertices rounded down, independently of
other sets. Thus satisfying A forces T. Repetition gives integer
multipliers. In BlossomQuota.lean, internal_bound proves the rounding
step by counting endpoints twice, and blossom_transfer combines the
bounds for arbitrary lists and general credit functions. With repeated
vertices in a Packing, cardinalities count occurrences.

## Exhaustive comparison

Run python blossom_quota_checks.py. The audit partitions labeled graphs
by vertex permutations, weights each representative by orbit size and
keeps graphs with 3k > n and no density violation. Each query takes a
positive target and one or two distinct other positive rows. Valid means
some matching meets the sources and every such matching meets the target.
The search compares integral vertex prices with adding one odd set of
unit price. It checks the returned inequalities independently.

| n | graphs | queries | valid | vertex | additional | additional after allowing source deletion |
|---|---:|---:|---:|---:|---:|---:|
| 5 | 925 | 11220 | 4910 | 3830 | 420 | 0 |
| 6 | 30304 | 592032 | 235281 | 85836 | 48855 | 0 |

The last column tests whether either singleton already works with vertex
prices. These are implication counts, not simultaneous row eliminations.
The gap between valid and certified queries leaves room for stronger rules.

## A strict single-source example

Let T induce K4 minus one edge and let D be a disjoint triangle. Take
the whole graph as the sole source. Here k = 3, q(T) = 5 - 4 = 1 and
q(V) = 8 - 6 = 2. The source allows a budget of one. All three triangle
edges require one excess unit, so summing their vertex inequalities gives
twice the triangle price at least three (triangle_cost in Lean). One
unit on D suffices. A matching taking one edge in each component attains
both demands exactly. The script checks all subsets and matchings.

This separates the two certificate families for the prescribed source.
The graph is disconnected and other rows may also imply T. The example
does not establish a reduction for critical graphs.
