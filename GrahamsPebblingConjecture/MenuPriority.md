# Priority packing for stable menus

Use the intervals and common finish H of MenuPacking.md. Give request j
a nonnegative integer reward w_j for complete service. Sort by decreasing
reward, breaking ties by input index. Let P_r be the first r requests,
D_r(i) their demand and C(i) the purchase depth. Put w_(d+1) = 0.

The exact maximum total reward is

    sum over r = 1..d of (w_r - w_(r+1)) (r - K_r)
    K_r = max({0} union {D_r(i) - C(i) : i <= H}).

The key point is simultaneous attainment. Optimizing each prefix
independently would not establish this formula.

## Priority order proof

Consider requests in priority order. Keep a request if adding it to
the accepted starts respects every depth constraint. Menus can be
repacked until the last decision. On rejection there is a saturated
split at or beyond the rejected start. Saturation persists since
accepted demand only increases and never exceeds depth. The rightmost
of these witnesses therefore sees every rejected request and remains
saturated. Its shortfall is exactly the number of rejections. Any
competing packing restricted to this prefix must lose at least that
many requests. With zero rejections the lower bound is immediate.

MenuPriority.lean records the newest start first. admit_exists builds
a history, Admit.attains supplies a disjoint packing, and Admit.optimal
proves the prefix bound without sorting starts. weighted_loss_le sums
these bounds for certified rows of reward gaps and rejection counts.
The interpretation of the rows follows by telescoping. A rejection at
position j occurs in exactly the prefixes r >= j, whose gaps sum to w_j.
Subtract the resulting minimum loss from total reward to get the formula.

## Coordinate order algorithm

menu_priority_checks.py instead sweeps starts and interval boundaries.
At each event insert arrivals, then evict the lowest priorities until
the remaining count fits the current depth. For any fixed P_r the heap
evicts a member of P_r only after exhausting lower priorities. Thus if
L prefix members have already been evicted, the updated loss is

    L' = L + max(0, D_r(i) - L - C(i)) = max(L, D_r(i) - C(i)).

Between events nothing changes. At termination the loss is K_r for
every prefix. Later evictions only relax earlier constraints, so pack
can assign disjoint menus to the survivors. Starts past H survive for
free. Sorting, heap operations and packing take O((n+d) log(n+d+2))
integer operations and O(n+d) space for n purchases and d requests.

For example, with H = 2 and one copy each of [0,1] and [2,2], a
reward-1 request starting at 0 must yield to a reward-5 request
starting at 2. This also shows why allocating purchases permanently
in start order can lose reward.

## Direct weighted theorem

MenuPriority.lean now also proves optimal_plan without assuming a list
of certified rows. Ordered 0 stores rewards in increasing order, with
the largest processed first. Plan records individual keep/drop decisions
so equal starts with different rewards remain distinguishable. The false
mode permits any feasible choice. A final feasible subset can be followed
in priority order since deleting later acceptances only decreases demand.

Write k,c for greedy rejection count and loss, and m,d for a competing
plan. For any common reward floor b, Plan.discounted proves

    c + b*m <= d + b*k.

In other words greedy minimizes loss with b deducted per rejection.
When adding a request worth w, use the induction hypothesis at floor w.
Rejecting this request adds zero discounted loss, whichever plan rejects
it. Lowering the floor to b adds (w-b) per rejection. The count comparison
k <= m on the enlarged prefix preserves the inequality. At zero floor
this gives the total reward claim. The all-reject plan initializes the
existence proof, and Plan.feasible plus pack_suffixes packs the chosen
starts. The theorem compares decision histories under Fits. MenuCertificate.lean formalizes the gap sum for rejected
reward. At floor b, a prefix ending at reward w adds (w-b) times
its witnessed shortage. LossBound.sound proves that the accumulated
sum plus b times the rejection count never exceeds actual loss.
Plan.tight_bound attains equality using a saturated split whenever
the count is positive. At floor zero, Plan.optimal_iff_certificate
therefore certifies even a competing history with different ties.
Subtracting this loss from total offered reward gives the displayed
service formula.

## From histories to allocations and back

MenuAllocation.lean closes the gap between the loss bound and actual
disjoint suffix menus. For a fixed sorted request list, the minimum
rejected reward over allocations equals the maximum certified loss.
LossBound.allocation gives the inequality for every allocation.
certified_allocation constructs matching witnesses by extracting
the kept and lost pairs from a greedy plan and packing its kept starts.

The allocation supplies two permutations. First, kept and lost
(start, reward) pairs together reproduce all requests. Second, the job
starts reproduce the kept starts. Jobs can be matched arbitrarily
within each start because reward has no effect on coverage. Equal
pairs retain their multiplicity. The stock permutation separately
prevents reuse of purchases. CanSkip.bound with zero skips now gives
Fits for the kept starts. In replay_partition, strip the next sorted
pair from either list, replay the remainder, then restore its decision.
Removing a kept pair decreases demand, so every intermediate history
remains feasible. No ordering of the supplied jobs is required.

The Python checker verifies explicit purchase indices and
scans sorted intervals up to the first uncovered integer. It accepts
sparse split witnesses in arbitrary order. An omitted prefix uses
the zero alternative in LossBound.step. Only positive shortages at
strict reward drops can contribute, so one row per distinct positive
reward suffices. Repeating a prefix would double count a gap and is
forbidden. With n requests, p purchases and h supplied rows the check
takes O(n log(n+2) + p log(p+2) + h(n+p)) operations. The implementation
of the sweeps and the checker remain outside Lean. The result assumes
independent purchases throughout and does not address shared moves.

## Independent upper bound

reward_certificate maintains signed changes in demand minus depth.
Compress all starts and interval events through H. A segment tree
stores each block's total change, maximum nonempty prefix sum and
earliest maximizing split. For adjacent blocks A and B the maximum
is the larger of A's maximum and A's total plus B's maximum. Favor
A on ties. Each new start through H increments one leaf, so each
priority prefix costs logarithmic time after sorting. Clamp the root
maximum at zero, using no witness for zero loss. Total time is
O((n+d) log(n+d+2)) with linear space, independent of integer span.

The slow _scan_certificate recomputes all events for each prefix.
Tests compare every witness and count with that scan, then recount
positive shortages directly. The Python oracle
enumerates purchase owners and compares both total reward and every
prefix count. Applying this result to a graph product still requires
jointly realizable purchases and additive service rewards.

After the builds in MenuPacking.md, run in PowerShell

    $env:LEAN_PATH = "."
    lean -o MenuDeficit.olean MenuDeficit.lean
    lean -o MenuPriority.olean MenuPriority.lean
    lean MenuCertificate.lean
    python -B menu_priority_checks.py

## Pricing a single additional purchase

Fix the existing stock. Sort requests by decreasing reward w_r and
append a zero reward sentinel. For each prefix r let k_r be its
minimum rejection count. When positive, let L_r and R_r be the
first and last splits maximizing demand minus depth through H=e+t.
A candidate (x,y) contributes exactly

    sum of w_r - w_(r+1) over r with k_r > 0, e-y <= L_r, R_r <= x+t.

Indeed, one new interval lowers the deficit by one throughout its
span. A positive maximum falls by one exactly when all maximizers
are hit. Integrality keeps every other split below the old maximum.
Zero loss cannot improve. Summing the resulting changes in served
prefix counts with the reward gaps gives the formula by telescoping.
Ties within a reward level have zero weight until its last request.

Both endpoints are nondecreasing on the positive rows. Between two
prefixes the increment in deficit is the number of new starts at or
before each split, hence nondecreasing in the split. If a later
maximizer i lies left of an earlier maximizer j, the old advantage
of j cannot decrease. Thus both splits must tie at both times.
Applying this to the first maximizers, then to the last, proves the
claim. Positive loss persists because demand only increases.
MenuMarginal.lean proves Admit.marginal, peak_exchange and the
resulting absence of holes in the improving rows (marginal_interval)
for arbitrary batches of starts. The implementation is outside Lean.

In purchase_gains the segment tree records the last integer before
the next event as each leaf's right endpoint, using H for the final
block. A tie takes the outermost endpoints of the two children.
For example, with no stock, H=10 and requests (0,9),(10,3), the
first peak spans [0,10]. Buying [0,9] gains zero even though it hits
the first maximizing split. Buying [10,10] gains three, while buying
[0,10] gains nine. Two binary searches locate the improving rows.
Prefix sums of reward gaps then give each gain in logarithmic time
after the original preprocessing, with linear storage. Each candidate
is considered separately. Gains need not add, since two intervals
can jointly cover a peak that neither covers alone.

After building MenuPriority.olean run

    lean MenuMarginal.lean
    python -B menu_marginal_checks.py
