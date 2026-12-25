## Vertex prices for residual matching constraints

For maximum degree k and vertex set S put
q(S) = max(0, e(S) - (k-1) floor(|S|/2)).
A matching M preserves the density inequality at degree k-1 on S
exactly when it contains at least q(S) internal edges of S.

Let A be a list of retained sets and T a proposed deletion. Write
I(S,e) for the indicator that both ends of e lie in S. Seek nonnegative
integer prices p with

    sum_{S in A} I(S,uv) <= I(T,uv) + p(u) + p(v)   for every graph edge uv
    q(T) + sum_v p(v) <= sum_{S in A} q(S).

Sum the first inequality over M. Each endpoint occurs at most once,
so the price term is bounded by the total budget. The retained quotas
and the second inequality now force the target quota. This permits
overlapping sources and repeated rows. Quota.lean proves the argument
for abstract credits and a list of available vertex occurrences.
For simple graphs enumerate each vertex once and use internal-edge
indicators. The translation from the project's Graph type is informal.

Run python quota_checks.py to replay. Process positive rows by increasing
cardinality, breaking ties by decreasing quota then increasing mask.
Only permanently retained rows can serve as sources. Try singles before
distinct pairs. On an underpaid edge every integral completion must
increase at least one endpoint price. Branching on those two choices
until budget exhaustion therefore decides feasibility for fixed sources.

Among all labeled graphs of orders five and six, 31,229 satisfy 3k > n
and every original density bound. Of 54,777 positive rows, 22,415 were
removed by singles and 154 by pairs, including 64 pairs with positive
price cost. These counts depend on order. Every certificate was checked
edge by edge and on every matching of its graph. Across 685,579 matchings
the reduced system agreed with direct residual density on all subsets.
This does not establish existence of a matching or residual colorability.
