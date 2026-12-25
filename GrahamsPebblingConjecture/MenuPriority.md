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
starts. The theorem compares decision histories under Fits. The passage
from arbitrary labelled menu assignments to such histories, the explicit
gap sum identity and the heap implementation remain on paper.

## Independent upper bound

reward_certificate scans the signed events afresh for every prefix,
returning a maximizing split for each positive deficiency. At any such
split at least that many requests must fail, so even a nonmaximizing
witness with the stated shortfall gives a valid reward upper bound.
The checker recounts each witness directly from the original intervals,
compares every prefix rank with owner enumeration and checks equality
of the bound and realized reward. The certificate costs
O(d(n+d) log(n+d+2)) operations and is separate from the fast allocator.

The coordinate sweep is tested in Python. The Python oracle
enumerates purchase owners and compares both total reward and every
prefix count. Applying this result to a graph product still requires
jointly realizable purchases and additive service rewards.

After the builds in MenuPacking.md, run in PowerShell

    $env:LEAN_PATH = "."
    lean -o MenuDeficit.olean MenuDeficit.lean
    lean MenuPriority.lean
    python -B menu_priority_checks.py
