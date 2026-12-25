# Exact deletion of matching quotas

For a positive target demand q, give the search a budget q − 1 of
target hits. A state consists of free vertices, outstanding source
demands and remaining budget. Stop successfully as soon as all
demands vanish. Otherwise try each affordable edge on free vertices,
remove its endpoints, subtract its credits from the demands with a
floor of zero, and debit its target hits.

In ExactQuota.lean, blocked_iff proves that a tree ruling out every
branch exists exactly when every source-feasible packing exceeds the
budget. The reverse direction uses induction on the available vertex
count. Restore.correct composes these certificates in reverse deletion
order. A row used as a premise may itself be removed later.

The Python implementation memoizes states and uses two shortcuts for
internal-edge counts. A demand of r requires at least 2r free vertices
in its set. An edge paying no outstanding demand can be dropped from a
witness, freeing both endpoints and never increasing cost. These
optimizations are justified here separately from the Lean tree proof.

## Separation from all rounded multipliers

Take the cycle 012345670 with chord 03. Require four edges overall
and one internal edge in each of {0,1,4,5} and {1,2,5,6}. Then 03
is forced. Avoiding it leaves just the two alternating perfect
matchings, whose source vectors are (4,2,0) and (4,0,2). Neither
works. The matching 03,12,45,67 meets all demands.

For any source weights, the average weighted credit on those two
matchings equals the weighted demand. Both earn zero target credit.
Thus even an exact maximum-excess potential costs at least the
weighted demand, contradicting the strict gap in rounded_transfer
for every target multiplier. This separation uses prescribed quotas.
It leaves open whether the same obstruction occurs for demands
derived from maximum degree.

## Exhaustive replay

Run python exact_quota_checks.py. For each labeled simple graph with
maximum degree k satisfying 3k > n and no overfull subset, test each
positive demand |E(S)| − (k−1) floor(|S|/2) in increasing mask order.
Delete it if the other current rows imply it. Compare each decision
and every returned witness with independent enumeration, then check
final equivalence on every matching.

| n | graphs | decisions | deletions | retained |
|---|---:|---:|---:|---:|
| 5 | 925 | 1795 | 790 | 1005 |
| 6 | 30304 | 52982 | 24276 | 28706 |

Each retained row has a private violating witness that survives
subsequent deletions because those only weaken its premises. Hence
the result is inclusion-minimal. Minimum cardinality would require
a separate argument.
