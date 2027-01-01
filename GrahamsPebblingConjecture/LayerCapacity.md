# Exact delivery through complete layers

Consider a singleton source, nonempty internal layers, and a singleton target.
Every two consecutive layers have all possible edges between them.
Edges within a layer are optional. Assume no edges skip layers. For a sufficient certificate one can
ignore extra edges and use any such subgraph, including in a Cartesian product.

For a layer with stocks x let P be the sum of their integer halves and O
the number of odd stocks. Given b incoming pebbles the maximum output is

    F(b) = P + min(b, floor((b + O)/2)).

Each arrival creates at most one new pair, and total stock gives the
second bound. Feed odd piles once each until exhausted, then pool the
remainder on any one pile. Thus layer order within a row is immaterial.
The minimum arrivals to emit at least k are

    d = max(0, k - P)
    B(k) = max(d, 2d - O).

Apply B from target to source, starting with the unmet target demand.
Double the final value to get the minimum source stock. Complete adjacency
is what allows each upstream output to be assigned independently.
The Lean theorem Pebbling.Layer.exact_threshold proves the equivalence
for the abstract forward allocation relation. The theorem forward_dominates
connects arbitrary finite Move sequences to this allocation relation.
The converse now holds for individual moves. For any first row X,
intermediate rows L (each nonempty), target stock t and goal g,
play_threshold proves

    some Play finishes with at least g iff required(L, max(g-t, 0)) ≤ P(X).

The first row can have several piles. Pool only their pairs. Two
singles at separate vertices supply no arrivals, even in a clique.

### Turning a budget into moves

The key invariant in realize is that an upstream row contains at
least b pairs and the remaining allocation promises n deliveries
on budget b. With positive b, take_pair removes two from one origin.
In the next row, fix_arrival searches the Emit proof for a pile
assigned a positive arrival count a. Increasing its stock by one
and decreasing a by one preserves the local payment inequality.
There is one subtle case. Emit.nil permits unused budget, so the
search may reach the last pile with no assigned arrivals anywhere.
Put the spare pebble there and decrease the unused budget instead.
Nonemptiness is needed precisely to have such a destination.

These two changes form a single Move.forward. At budget zero the
receiving row already contains enough pairs for its promised output
by upper. Freeze the previous row and recurse on the shorter chain.
The final interface pays directly into the singleton target. Thus
every Through witness admits a play ending with exactly t+n, even
when some available pairs go unused. The threshold uses “at least”
because its allocation witness can exceed the requested goal.

## Why backward and within-layer moves cannot help

Evaluate the successive F functions starting with half the source stock
rounded down and add the current target stock. This potential is
nondecreasing and 1-Lipschitz in the input to each stage, as both branches
of the minimum have these properties. Adding one stock pebble to any
layer raises its output by at most one (check the two parities). Removing
two lowers it by exactly one at fixed input.

A forward move lowers the outgoing budget of its origin by one. At the
receiving layer the newly placed pebble merely fixes the destination of
one formerly free arrival, so its optimum cannot increase. For a move
into the target the gain cancels the loss. A backward move adds at most
one to the upstream output. This raises the output of the downstream
layer by at most one before accounting for the pair spent there, which
lowers it by one. If the pair came from the target the loss is two.
For a within-layer move, first remove the pair. The new single
is worth at most one extra arrival at that same layer, so the output
cannot exceed its previous value. Move.within even allows depositing
back at the origin, a harmless relaxation. Monotonicity propagates both comparisons through the remaining layers.
The potential therefore bounds every attainable target stock, and the
forward construction attains it.

## Example and checks

With layers [1,1,2] and [3,0], a goal of three requires three arrivals
at the second layer and two at the first. Four source pebbles suffice.
With only three source pebbles the outputs are two and two.

Run lean LayerCapacity.lean and python layer_capacity_checks.py here.
The Python oracle enumerates single legal moves in both orientations
and separately with forward edges alone. Each move decreases total
stock, so memoized recursion is finite. The tests cover six width
patterns, stocks 0 through 3 and source budgets 0 through 6.
The calculation does not bound arbitrary product graphs from above
when edges or vertices outside the selected chain can contribute.

The second suite checks 25,616 configurations with complete internal
cliques, including odd source stocks and occupied targets. It replays
each greedy forward witness and checks the inverse at the optimum
and one above it.

The multi-source suite checks 12,544 configurations on four shapes,
including a direct interface. Both witness suites check after each
move that the target stock plus remaining forward capacity equals
the unrestricted optimum. This tests the destination choices as well
as the final count. For example, with rows [2,2], [1,1], [0], sending
both arrivals to the same pile loses one delivery.

## Application to Cartesian products

Partition the entire connected product by decreasing distance to the
target. Every edge stays in one row or crosses one interface, by the
triangle inequality. Completing each interface therefore gives an upper
bound via play_bound with zero initial arrivals, even when the farthest
row contains many vertices. This gives a necessary condition for
solvability. For example, on the path with vertices -2 through 2 rooted
at 0, put two pebbles at -2 and one at 1. Completion predicts one
delivery, but the only legal move leaves singles at -1 and 1. Thus a
product proof using these rows still has to control which arrivals
can reach which odd piles.

## Exact rooted quota for a complete chain

Take singleton endpoints, d nonempty intermediate rows and quota q ≥ 1
at the target. Let W_j be the sum of the j largest intermediate widths,
with W_0 = 0. The least total guaranteeing q pebbles is

    max over 0 ≤ j ≤ d of  W_j + q * 2^(d+1-j).

In particular the order of widths has no effect on this worst case,
although it matters for individual configurations. For widths 9 and 1
the three candidates for one pebble are 8, 13 and 12. A failing stock
puts three on the source, one on each vertex of the wide row and zero
elsewhere. For quota three the maximum shifts to 24.

### Recurrence proved in Lean

Read intermediate rows from the target outward in flow and extremal.
Let F(k) denote the largest stock with empty target and output at most k.
A bare source allows 2k+1. Adding a width w next to the target gives

    F_new(k) = max(w + F(k), F(2k+1)).

Induction gives F(b) ≥ F(a) + 2(b-a) for b ≥ a. Suppose the old
chain emits b and the new row has p pairs and o odd piles. If b ≤ o,
then p+b ≤ k, so row stock is at most w+2(k-b). Growth absorbs the
second term. If b > o, then 2p+o+b ≤ 2k+1, so growth up to 2k+1
absorbs the entire row. For equality the second branch uses an empty
row. When the first branch wins, growth forces w ≥ 2(k+1), so a row
of singles transmits all k arrivals.

quota_guarantee uses growth again to include initial target stock and
produces a Through allocation. quota_play realizes it by individual moves.
quota_obstruction rules out every Play
above k for a matching witness. These results formalize the recurrence.
For the displayed closed form, expand the recurrence with k=q-1.
Each first branch contributes its width and each second branch doubles
the current quota. For j first branches the source term is therefore
q * 2^(d+1-j) - 1. Choosing the j largest widths and adding one for
the guarantee proves the formula used by rooted_number in Python.

### Product lower bound

For a product root with a unique farthest vertex, the distance completion
has precisely these endpoints. Its failing witness also fails in the
original product. Obtain widths by convolving the two factor distance
counts and dropping both endpoints. For instance, take two copies of
the graph with singleton ends and five common middle neighbors, rooted
at an end. The product counts are (1,10,27,10,1). For quota one the
candidates are 16, 35, 41 and 49. Thus the rooted number is at least
49, equal to the vertex count as a lower bound. Completion alone gives
no corresponding upper bound for Graham's conjecture.

The Python suite compares the sorted formula with the recurrence on
4,095 inputs and enumerates all configurations at both boundary totals
for five small cases using the unrestricted move oracle.

## Arbitrary farthest rows

For m ≥ 1 source vertices and a singleton target at positive distance,
the exact quota threshold becomes

    m - 1 + max over 0 ≤ j ≤ d of W_j + q * 2^(d+1-j).

In Lean, proxy_play identifies the reachable quotas of a source row X
with those of a singleton carrying 2P(X)+1. The row has at most
2P(X)+m pebbles. Thus a total at least extremal ws (q-1) + m
forces the singleton configuration above the previous failure bound
(wide_quota_play). For sharpness, keep the old source pile and put a
single on every other source vertex. This preserves the pair count, so
even backward and lateral moves cannot rescue the configuration
(wide_quota_obstruction). The separate theorem extremal_perm proves
order independence by expanding both recurrences at an adjacent swap.
The two mixed branches exchange places.

To construct a witness directly, choose a maximizing j. Put one pebble
at each vertex in the j widest internal rows and leave other internal
rows empty. Put q * 2^(d+1-j) - 1 on one source vertex and pad as above.
A full row emits at most its input and an empty row halves it, rounding
down. Together with the source division this bounds delivery by q-1.
In fact each selected width is at least q * 2^(d+1-j) by comparison
with candidate j-1 when j > 0. Thus every full row can pass its entire
input and the bound is attained in the completion.

For example, factor distance counts (1,1,2) and (1,1) convolve to
(1,2,3,2). The three threshold candidates including padding are 9, 8
and 8. A stack of seven and a separate single in the farthest row fail
to reach the root even after completion. This gives a lower bound of
nine on an eight-vertex product. product_obstruction returns this
witness in farthest-first order. Assign its entries arbitrarily within
each distance class. The graph-to-layer argument remains informal.

The expanded tests compare the three-source formula and witnesses
against the recurrence on all 4,095 inputs. Nine small shapes and
quotas give 21,880 configurations across the two boundary totals.

## Collecting across a Cartesian product

Fix a root (g,h) in G × H. Suppose G contains a spanning complete
chain ending at g. Write A(q) for its rooted quota threshold, n for
the order of H and B for a rooted one-pebble guarantee at h in H.
First play independently in the n copies of G to collect pebbles
on {g} × H. Then play inside this copy of H. The exact threshold for
collecting B in total using just the chain edges in phase one is

    T = (n-1)(A(1)-1) + A(B).

This gives a sufficient test for Graham's bound at the chosen root
whenever T ≤ π(G)π(H). For instance take the width-five chain
(two singleton ends with five common neighbors) and the five-vertex
path rooted at an end. Here A(1)=7, B=16 by successive halving,
and A(16)=64. Thus T=88 ≤ 7·16, using the order and the path stack
as lower bounds on the two global numbers.

To prove the formula let C(k)=A(k+1)-1, the largest mass delivering
at most k. The recurrence preserves midpoint convexity at every
integer stride since the second branch doubles the stride and the
maximum of two convex functions preserves the midpoint inequality.
Thus the first differences are nondecreasing. Summing them gives

    C(a) + C(b) ≤ C(0) + C(a+b).

Consequently any total output at most B-1 allows at most T-1 initial
pebbles. Equality is realized by one sharp obstruction for quota B
and n-1 sharp obstructions for quota one. In Lean, extremal_midpoint
through fiber_sharp prove the numerical claims. Fiber.paid repeatedly
applies wide_quota_play until the achieved output accounts for the
mass, with the remaining gap to that mass as induction budget.
collect supplies individual Play witnesses via ParallelPlay. The
identification with Cartesian fibers and the second phase are informal.

### Using the positions in a clique

For H=K_n the exact threshold for success under this phase restriction is

    S = A(1) + (n-1)(A(2)-1).

Indeed failure requires zero output at h and at most one everywhere
else. These caps suffice for failure since no clique move can start.
Independent sharp obstructions attain all caps simultaneously in the
chain model. clique_collect proves the sufficient disjunction in Lean.
For the width-five chain and K₃, A(1), A(2), A(3) are 7, 9, 12.
Hence T=24 and S=23. The failing mass 22 splits as 6+8+8.
In general growth forces A(2) ≥ A(1)+2, so S ≥ nA(1)+n-1.
Even this position-sensitive strategy cannot reach nA(1) for n>1.
Moves between fibers away from g remain available in the full graph.

Run python -B fiber_checks.py for unrestricted single-fiber enumeration,
dynamic programming over all splits of each output cap, direct replay
of concentrated obstructions, and a separate clique move oracle.

### Arbitrary quotas at a universal target

Suppose h is adjacent to all n-1 other vertices, with n at least two.
For quota q ≥ 1 the exact two-phase threshold is

    A(1) + (n-2)(A(2)-1) + A(2q)-1.

For n=1 use A(q). Edges among neighbors have no effect. Given root
output u and neighbor outputs x, the maximum second-phase delivery is
u + Σ floor(xᵢ/2). Direct moves attain this potential. A move between
neighbors loses one pair and creates at most one, and a move out of h
loses two units and creates at most one. This argument also bounds
unrestricted second-phase play.

Write C(j)=A(j+1)-1. A neighbor contributing j pairs costs at most
C(2j+1) in initial mass. This is exactly the old cost function with
a singleton layer prepended, by growth (pair_cost). Thus fiber_bound
concentrates all s pairs onto one neighbor. The root can be emptied
in the numerical optimization since

    C(u) + C(2s+1) ≤ C(0) + C(u+2s+1) ≤ C(0) + C(2(u+s)+1).

For failure u+s ≤ q-1. Equality in the resulting mass bound is
attained with outputs zero at h, 2q-1 at one neighbor and one at
each remaining neighbor, using independent sharp chain configurations.
Lean proves the first-phase witnesses and pair budget in universal_collect
and the extremizing neighbor vector in universal_sharp.
Theorem universal_iff now proves the second-phase criterion in the
complete neighbor row model. universal_play composes the two phases,
and universal_obstruction bounds all plays from the sharp output vector.
The upper bound on delivery also holds after deleting neighbor edges.
Direct collection uses only edges to the root.

### Arbitrary rooted trees in the second phase

Use the same chain fiber at every vertex. Let h(v) be the greatest
distance from v to a descendant, r the root, and n the order. Define

    G(h,k) = C(2^h (k+1) - 1) - C(2^h - 1).

The exact two-phase threshold for quota q ≥ 1 is

    1 + n C(0) + Σ_{v ≠ r} G(h(v),1) + G(h(r),q-1).

Here is a proof including the optimization over all output vectors.
For outputs x define D(v) recursively as x(v) plus the sum of
floor(D(c)/2) over children c. Postorder collection attains D(r).
An upward move subtracts two from the child's value and adds one
at its parent, leaving the parent's value unchanged. A downward move
adds one at the child and subtracts two at the parent, so the parent
loses at least one. Monotonicity propagates both bounds to r.

Let F(v,k) maximize total initial mass below and including v subject
to D(v) ≤ k, taking x to be the maximum independent fiber outputs.
Equivalently maximize the sum of C(x) over output caps. Each cap
has a sharp fiber witness and decreasing outputs preserves feasibility.
We claim F(v,k) = F(v,0) + G(h(v),k). This holds at leaves.
At an internal vertex assign u units to its own output and j_c
to each child's pair contribution, with u + Σ j_c ≤ k. For fixed
budgets the maximum is

    C(u) + Σ F(c,2j_c+1).

Its constant part is F(v,0) = C(0) + Σ [F(c,0) + G(h(c),1)].
By induction each child's gain over that baseline is G(h(c)+1,j_c),
by substitution. The local gain is G(0,u). For a ≤ b we have

    G(a,x) + G(b,y) ≤ G(b,x+y).

Indeed C is discretely convex since its recurrence takes pointwise
maxima of convex sequences with affine index maps. Moving the first
increment to the end of the second starts it farther right and
increases its length. Lean proves these steps in convex_cost,
block_gain and branch_merge with s = 2^a - 1 and t = 2^b - 1.
Thus merging everything into a tallest child gives the claimed gain,
attained by giving it all k units. Expanding the constant part proves
the formula. Tree.upper and Tree.sharp formalize the optimization over cap
assignments in Lean. Tree.graft adds one child to an existing root,
so induction covers arbitrary finite branching. Tree.scale stores
2^h - 1. The mixed-tree move proof below also covers uniform fibers.

To realize failure, start the root with budget q-1. Each internal
vertex of budget k keeps zero, passes budget 2k+1 to one tallest
child and one to every other child. Leaves keep their budgets.
For example, the width-five fiber on the tree with parents (0,0,1)
has heights (2,1,0,0). For quota one the caps are (0,0,1,3),
giving failing mass 6+6+8+15 = 35 and threshold 36.

Run python -B tree_checks.py for an independent bidirectional move
search on all parent-before-child trees through four vertices and
quotas one through three. The script also reconstructs the individual
fiber configurations. These thresholds apply only to separate phases.
Exchanges away from the designated fiber roots can change the answer
for unrestricted product pebbling.

## Different chain fibers at different vertices

Let C_v be the local failing mass function and put
B = C_v(0) + sum_c F(c,1). Then

    F(v,k) = B + max( C_v(k) - C_v(0),
                      max_c [F(c,2k+1) - F(c,1)] ).

For leaves take just the local term. To prove the recurrence,
inductively represent each child function as a maximum of affine
lines of positive slope, as already holds for the local cost.
Fix one active line for each summand at an optimal budget split.
With those lines fixed, assigning all k units to a largest slope
can only improve the sum. Re-evaluating the maxima there can only
increase it further. This proves an endpoint is optimal, including
for integer budgets. The displayed recurrence preserves the line
representation and closes the induction.

In mixed_certificate a child line a*x+b becomes a line of slope
2a and intercept B-F(c,1)+a+b. Equal slopes need only the largest
intercept. The surviving slopes at v are powers of two with exponent
at most max_u [distance(v,u) + 1 + len(widths_u)] over descendants
including v. Thus the number of lines is independent of the quota.
Backtracking re-evaluates the winning child at its assigned budget.

For a root with intermediate widths (10,10) and a child with none,
both with source width one, B = 21 + 3 = 24. The child gain is 4k
and the local gain is max(2k, 4k-8, 8k-14). At quota four the caps
(0,7) give threshold 37. At quota five (4,1) give threshold 43.
A fixed tallest-child rule would miss this switch. The switch is possible
because a steep local line may have a low intercept.

## Formal mixed-tree maximum

In Lean, Mixed.T.graft a b attaches the root of b as one additional
child of the root of a. Mixed.Plan records total mass and output,
using the extremal local mass at each cap (extra = source width
minus one). Mixed.maximum proves that cost t k is attained with
output exactly k and dominates all such plans of output at most k.
For actual local configurations the local extremal bound permits
replacement by these maximal masses at fixed outputs.

The proof avoids affine lines. If j units come from the new child,
monotonicity permits its output to be raised to 2j+1. Write f for
the old cost and g(j) for the new child's cost at 2j+1. Both are
discretely convex, since taking every other term adds two successive
first differences. Moving one unit from right to left changes the sum by

    [f(x+1) - f(x)] - [g(j+1) - g(j)]

at the split (x,j+1). This change increases weakly as x rises and j
falls. Hence a nonnegative step can be continued to the left endpoint.
Otherwise undoing the step improves the split and reduces x, giving
Mixed.endpoint by induction. The maximum of the two endpoint costs
is again convex, closing the tree induction. Either endpoint can be
realized by grafting the corresponding sharp plans.

Run python -B tree_checks.py to compare the line algorithm with full
integer split enumeration for quotas 1 through 40 on three branching
trees with four rotations of the fiber types. The check recomputes
both delivered output and mass from the returned caps. The theorem
concerns the two-phase model only.

## When the quota dependence becomes linear

Write F(k) = cost t k and H(q) = F(q-1)+1 for the two-phase threshold.
Mixed.costTail proves that H(q+1)-H(q) equals S for every q >= H(1).
Here S is the largest 2^(depth(v)+1+len(widths_v)) over vertices.
In particular the eventual increment ignores the sizes of the layers,
although those sizes can delay the transition.

The induction maintains S*k <= F(k) and an upper bound S on every
increment. Summing gives F(k) <= S*k+F(0). For a maximum of two
branches with slopes S > R, the slower branch G satisfies

    G(k) <= R*k + G(0) <= (R+1)*k <= S*k <= F(k)

as soon as k >= G(0). At the maximum's zero-budget value both branches
have stabilized by induction, so the faster branch wins thereafter.
Equal slopes allow either branch. Taking odd arguments doubles the
slope and preserves the bound on the transition since F(0) <= F(1).
Adding a nonnegative side cost only increases the allowed delay.

For the exact first quota, mixed_tail uses the steepest root line S*k+B
after equal slopes have been merged. Every other line a*k+b requires
k >= ceil((b-B)/(S-a)). The largest of these bounds and zero gives
the first winning budget, including ties. Before it the threshold is
strictly above the extrapolated line, so stabilization cannot start
earlier. In quota coordinates the line is S*q + B + 1 - S.

The (10,10) example above gives H(q) = 8*q+3 from q=5, well before
the uniform guarantee q=25. At q=4 the actual 37 exceeds the predicted
35. The split tests compare line equality with the onset predicate
at quotas 1 through 40 and also evaluate certificates at 10^50.


## From mixed caps to individual moves

Mixed.Board stores stock and fiber parameters at each vertex. A graft
keeps the left root and adds an edge to the right root. Step permits
moves within either component or across that edge in either direction.

Replacing root stock changes delivery by exactly the stock difference
(delivery_put). An upward move thus gains one on the left and loses
exactly one after halving on the right. A downward move costs two and
recovers at most one. Run.bound propagates these inequalities through
any sequence. For attain, optimize each component independently, lift
both runs into the graft and drain all pairs from the right root.
Board.reachable therefore characterizes success under arbitrary moves.

Priced charges each initial stock x its maximum local mass C_v(x).
Priced.plan and Plan.board translate between boards and numerical plans.
Mixed.losing_maximum gives a board of charge cost t k losing quota k+1
and a winning run for every board of larger charge. The concrete two-phase theorem below discharges the
remaining obligation to realize the charges using actual piles.

### All targets in two passes

Let d be the postorder delivery at child i. Once the full optimum D
at its parent is known, cutting this edge leaves D - floor(d/2) on
the parent side. Thus the full optimum at i is

    d + floor((D - floor(d/2))/2).

Subtract before halving to avoid counting stock twice. Adjacent piles
of sizes one and two yield optima two and two. Sending half the first
optimum back without subtraction would predict three at the second.
Each optimum describes a separate run.

In tree_checks.py, deliveries computes all optima in linear time under
unit-cost arithmetic. collect_moves reroots for one postorder run.
check_roots compares 129,444 tree, stock and target combinations with
bidirectional search, covering all parent-before-child arrays through
five vertices and stocks zero through three. It checks legality and
preservation of the chosen optimum after each move.

## Sharp two-phase thresholds on concrete fibers

Mixed.two_phase_maximum proves that the largest losing mass for quota
k+1 is cost t k. Input t m records every pile at total mass m, including
initial stock on the tree. Valid excludes zero internal widths and the
source width is one plus the extra parameter. Harvest permits independent
Play sequences in the fibers. Wins then permits a Board.Run on their
singleton targets. A single global switch suffices since distinct fibers
have disjoint piles.

For the upper bound, a fiber of mass M needs some attainable output u
whose charge C(u) covers M. Start with C(M) ≥ M by growth. Descend from
index j+1 to j whenever C(j) still covers M. At the first failed test,
wide_quota_play delivers at least j+1, which suffices by monotonicity.
At zero, simply keep the initial target stock. Thus Input.covered adds
actual charges over the tree without assuming that a fiber spends its
entire mass or that a prescribed output is attained exactly.

For sharpness, Priced.obstruction replaces each charged vertex by a
wide_quota_obstruction of exactly that mass. Every possible harvest
has delivery bounded by the priced plan, since addition and halving
preserve order. Run.bound keeps that bound through arbitrary tree moves.
This direction must cover even harvests different from the one chosen
by the constructive algorithm.

Run `python -B phase_checks.py` to replay individual moves and compare
against exhaustive search. The oracle can switch at any state, including
before the first move. It permits reverse and within-row moves before
switching and both tree directions afterwards. The tests cover 12 cases and
124,966 configurations from zero through their respective thresholds.

For identical fibers embedded in a Cartesian product, the upper bound
gives a sufficient strategy for the specified target.

## Arbitrary interleaving at the singleton targets

Mixed.normalize proves quota equivalence for every input. Position.Run
retains the residual piles during tree transfers and allows a return to
any fiber at any time. Mixed.interleaved_maximum therefore gives the
same largest losing mass, cost t k, for quota k+1.

Assign each fiber its forward potential including target stock. Combine
subtree values A and B as A + floor(B/2) when attaching B below A.
Changing the root stock by one changes the subtree value by exactly
one because the root contribution never passes through a floor.
Thus an upward move gains one in A and loses exactly one after halving
B. A downward move costs two in A and gains at most one after halving
B. Local play cannot raise the fiber potential. Monotonicity carries
all three bounds through every enclosing graft.

The value bounds the actual root stock and is attainable by collecting
each subtree and draining its root pairs. The separate harvest witness
in Mixed.optimal lets all local moves finish first. The Python oracle
also searches the union of both edge sets at every step and compares
both optima with the replayed schedule on all cases above.

The restriction on cross edges matters even on a square. Take two
single-edge fibers with one pebble at the root fiber's source, two
at the other source and both targets empty. The value is zero.
The extra Cartesian edge between sources lets the second source
supply the missing pebble to the first, which then reaches the root.

## Worst delivery at a prescribed mass

Let C(k) be the maximum mass with optimal delivery at most k. For each
mixed tree define G(m) as the least k with m <= C(k). The Lean theorem
Mixed.guarantee_le proves this equivalence directly by recursion.
A single edge gives floor(m/2). Extra source vertices absorb one each.
At a graft with left and right cost functions A and B, the inverse is

    min(G_A(m - B(1)), floor(G_B(m - A(0)) / 2)).

Subtractions saturate at zero. The two terms invert the two ways of
placing all surplus on one side. In particular the right branch can
hide 2k+1 units, so its inverse rounds down even when the local
guarantee is odd. The same rule applies to a layer of width w with
the first deduction replaced by w and the second by zero.

Mixed.guarantee_exact handles all masses at least m. To show sharpness
at exactly m, start from the obstruction of mass C(G(m)) and delete
the excess. Deleting a pebble can increase the number of odd piles.
Nevertheless row capacity is the minimum of pairs + arrivals and
floor((row mass + arrivals)/2), both monotone under deletion.
Mixed.trim preserves row lengths and bounds delivery through all grafts.
Mixed.worst_delivery therefore realizes G(m) exactly.

Python mixed_inverse uses the existing root envelope. Each line a*k+b
first reaches m at max(0, ceil((m-b)/a)). Take the minimum and recover
the allocation at that budget. This avoids searching over mass or quota.
For the two fibers [((10, 10), 1), ((), 1)] with parents (0,), masses
37 through 42 guarantee four and 43 guarantees five. The tests also
probe both sides of the threshold for quota 10**100. In phase_checks.py,
worst_board returns the guarantee and a trimmed configuration attaining it.
All conclusions here retain the singleton cross-edge restriction.

## First mass with a permanent delivery increment

Write S for the eventual slope of C and K for the least budget from
which every step of C has size S. Mixed.onset_exact gives the least M
such that G(n+S) = G(n)+1 for all n >= M.

    K = 0    M = max(0, C(0)+1-S)
    K > 0    M = C(K-1)+1

Indeed a short step at k forces failure at n = C(k), since n+S
exceeds C(k+1). Conversely, once all such masses are behind us,
n+S <= C(k+1) iff n <= C(k) for every k. The forward implication
uses the global step bound. The reverse uses equality whenever
C(k) >= n. These tests determine the shifted guarantee provided
n+S exceeds C(0), explaining the correction when K is zero.

In tree_checks.py, inverse_tail takes K from the first quota K+1
where the steepest line dominates. In the two-fiber example above,
K = 4 and M = 37. Adding eight pebbles at mass 36 raises delivery
from three to five. From 37 onward it always adds exactly one.
## Sharp gains for an arbitrary mass increment

Fix d >= 0. Compare worst deliveries at two masses by writing
D(n) = G(n+d) - G(n). The two worst configurations can differ.
This comparison does not prescribe where to place extra pebbles on
a given board. Under the same singleton cross-edge assumption,

    max D = G(C(0)+d)
    min D = min(G(d), floor(d/S)).

For the maximum put k = G(n), r = G(C(0)+d). Convexity gives
C(k+r)-C(k) >= C(r)-C(0) >= d by comparing r successive increments
(Mixed.interval_compare). Since C(k) >= n, delivery at n+d is at
most k+r. Taking n = C(0) attains equality for every d (gain_max).

For the minimum let q = floor(d/S). If k is positive, then
C(k-1) < n and C(k-1+q) <= C(k-1)+q*S < n+d. Thus delivery rises
by at least q. If k is zero, monotonicity gives at least G(d)
(gain_min_bound). Mass zero realizes G(d). At mass C(K)+1, the
next q full periods and the remaining fewer than S pebbles give
exactly q additional deliveries by the affine tail (stable_gain).
These witnesses prove gain_min_attained.

tree_checks.gain_extrema returns both extrema with starting masses
using a constant number of envelope queries independent of d.
In the two-fiber example, adding eight can give zero gain from
mass zero or two from mass 24. The tests compare both witnesses
and bounds with forward threshold tables through two periods of
increments, including d = 0.

## Counting gains over a finite mass range

For N > 0, count starting masses 0 <= m < N with gain at least
r+1 after adding d. Put K = G(N-1)+1 and define

    E(k,r) = max(0, min(N,C(k)+1) - max(0,C(k+r)+1-d)).
    A(K,r) = sum over 0 <= k < K of E(k,r).

The answer is A(K,r) - A(K-1,r+1). Mixed.excess_count identifies
E with the number of m satisfying G(m) <= k and G(m+d) > k+r.
Indeed the first test imposes the exclusive upper endpoint, the
second the inclusive lower endpoint. In the kth summand remove
those with G(m) < k by subtracting E(k-1,r+1) when k > 0.
The shifted test on G(m+d) stays identical. Each surviving mass
now occurs exactly once, at k = G(m). Mixed.gain_tally proves
the identity for any K with the extra restriction G(m) < K.
Our choice includes every m by guarantee_le and monotonicity.

In tree_checks.gain_count, positive E requires precisely

    C(k+r) - C(k) < d    and    C(k+r)+1 < N+d.

Both left sides are nondecreasing by interval_compare and mono.
Binary search finds the prefix satisfying both. On this prefix
the upper endpoint saturates at N starting at G(N-1), and the
lower endpoint becomes positive when k+r reaches G(d).
Thus a constant number of sums of C over integer intervals suffices.
The implementation builds the upper envelope in increasing slope
order, popping lines whose integer interval becomes empty, then
sums each active line by arithmetic progression. For L root lines
after construction, this takes O(L log(L+1) + L log(K+1))
arithmetic operations, independent of the number of masses scanned
by a direct enumeration. Lean proves the counting identity. The
envelope evaluation and search are tested in Python.

For the two-fiber example with N = 50 and d = 8 the counts for
targets 0 through 3 are 50, 33, 14, 0. Taking adjacent differences
gives 17 masses with no gain, 19 with gain one and 14 with gain two.

## First and last masses achieving a gain

For a positive target r+1 and a lower bound n, put k = G(n).
The least qualifying mass at or above n, if one exists, is

    x = max(n, C(k+r)+1-d).

It exists exactly when x <= C(k). Indeed G stays equal to k
from n through C(k), where the shifted mass must exceed C(k+r).
Every later plateau has a weakly larger window C(j+r)-C(j)
by interval_compare. Thus failure at the current endpoint rules
out the entire suffix. Conversely even a successful endpoint
can be followed by a gap when G increases.

With eventual slope S, hits occur arbitrarily far out exactly
when r*S < d. The window bound gives a successful endpoint
above any lower bound in this case. Otherwise the first affine
tail budget K already fails, including at equality. Binary search
between k and K finds adjacent winning and losing budgets j,j+1.
The last hit is C(j). Mixed.next_hit, last_hit and unbounded_hits
prove these claims in Lean. The Python implementation gain_span
uses O(L) arithmetic operations after building L root lines for
an empty or unbounded answer and O(L log(K+2)) for a finite span.

For a single fiber of source width one and one layer of width
2H+2 (H positive), C(k) = max(4k+3, 2k+2H+3). With d=3 and
target two, exactly the endpoints of budgets 0 through H-1 win.
The first is 2H+3 and the last is 4H+1. The regression uses
H = 10^100. Small tests instead enumerate gains through a full
period beyond inverse onset to distinguish finite and recurring hits.

## Certifying an uninterrupted gain

For n <= u and positive target q, let G(u) = j+1. Mixed.interval_hits
proves that every mass in [n,u] gains at least q under increment d
exactly when n qualifies and either C(j) < n or

    C(j+q) - C(j) <= d.

Indeed, if the interval crosses C(j), test C(j)+1 for necessity.
For sufficiency, each earlier crossed boundary has a weakly smaller
q-step window by convexity. Within a plateau the gain can only rise.
If G(u) = 0 the entire interval lies on one plateau, so n alone suffices.

Thus first_miss checks n, then searches for the least j >= G(n)
whose window exceeds d. The first miss is C(j)+1. If q*S <= d
no such boundary exists. Otherwise max(G(n), K) brackets the search
for affine onset K, giving O(L log(K+2)) arithmetic operations after
building the L root lines. For the wide fiber above, starting at
2H+3 with d=2 and q=1, the first miss is 4H+4. All H preceding
windows have length exactly two, so equality must count as success.

## Matching edges in a Cartesian product with a clique

Let G be connected on v vertices, with p the one-pebble number at a
specified vertex t. Thus p >= v by placing one pebble everywhere except t.
For n >= 2, a sufficient mass at (t,0) in G □ K_n is

    B = max(n*v, 2*p - 1 + (n-1)*(v-1)).

In particular B <= n*p exactly when

    n + (n-2)*(p-v) >= v.

This gives the rooted Graham bound under that condition. For the
unrooted conclusion one may take p to be the global pebbling number
throughout, since it suffices for every t and the clique has number n.
For example, a five-vertex path rooted at an endpoint has p = 16.
For three copies B = 39 compared with the product budget 48. For two
copies the test only certifies v <= 2. No sharpness is claimed for B.

Suppose the target is empty. At mass at least n*v some pile has a pair.
Call the copies other than zero donors. If a donor is occupied everywhere,
use the pair to start a pair at the matching vertex of that donor, or
keep it there if it already belongs to that donor. Follow a simple path
to t, paying two at each step and landing on a fresh occupied vertex.
The last pair crosses to (t,0). This uses completeness of the clique
even between donors. Having only a universal target need not supply the
first matching edge.

Otherwise every donor has a vacancy. Send all its pairs directly to
copy zero. At most v-1 singles per donor remain. If the initial mass
is M, copy zero started with A and ends with Z, then

    2*Z >= M + A - (n-1)*(v-1) >= 2*p - 1.

Hence Z >= p by integrality. Solve locally. Sweeping without the relay
case would only allow a deduction of v per donor. The saving matters
even for paths. For three copies of a three-vertex path rooted at an
endpoint the bound drops from 13 to 11, crossing the product budget 12.

CliqueProduct.lean proves the pointwise sweep accounting, existence
of the relay data or a sufficient gathered pile (product_bound), and
the product-budget specialization (graham). Its N is v-1 and d is n-2.
The hypothesis that some entry in copy zero is empty follows from the
empty target. relay_path proves the payments on a supplied simple path
in travel order. Choosing the path in a connected graph, interpreting
coordinates as Cartesian edges and applying the definition of p are
the graph-theoretic steps outside this Lean model.

Run python -B clique_product_checks.py for individual move witnesses
on complete-layer graphs. It uses rooted_number and forward_moves
for the local step. The replay checks adjacency, payment and final
stock on the original product coordinates. Six small cases exhaust
52,212 boards of mass B with empty target, including 16,655 relays.
A separate case requires crossing between donors before traversing
the path. These checks certify a strategy, without testing optimality.
## All clique sizes and positive quotas for complete chains

Let G be a complete chain rooted at its singleton target g, with m
source vertices and rooted quota threshold A(q). Let h be a universal
vertex of an n-vertex graph H. Then n A(q) pebbles suffice to place
q at (g,h) in the Cartesian product, for every q ≥ 1. For example,
two copies of the three-vertex path rooted at an endpoint need only
eight for quota one by this argument. The earlier relay test asks
for nine. For the four-cycle every root gives widths (1,2,1), so
this yields the global Graham bound against every clique.

For a donor configuration X define L(X) as the sum of rounded-up
halves. It equals the mass lost from the accounting when we replace
the donor by the arrivals from sweeping all its pairs. The key is

    delivery(X) < 2q  implies  L(X) ≤ A(q).

To see this, define H_ws(k) by the extremal recurrence with base k
instead of 2k+1. Its increments are at least one by induction.
For an empty target and output at most k we have L ≤ m + H_ws(k).
At the source this counts pairs and at most m odd piles. For a new
row with p pairs, o odd piles, width w and b arrivals, add p+o.
If b ≤ o then p+o ≤ k-b+w, absorbed by growth to k and the width
term. Otherwise p+o ≤ 2k+1-b, absorbed by growth to 2k+1.
Initial target stock t costs at most t in L and reduces the output
budget by t, so growth absorbs it too. Both recurrence branches
preserve the identity H_ws(2k+1) = extremal ws k. Taking k=q-1
in this identity proves the claim. Equality is possible even for
a single edge with 4q-1 pebbles at the source.

If a donor can deliver 2q locally, do so and cross the matching edge
q times. Otherwise sweep all donors from their original positions.
The target copy receives enough to hold at least

    n A(q) - (n-1) A(q) = A(q).

Apply wide_quota_play there. No edges between donors are used.
LayerCapacity.lean proves the local alternative in double_or_sweep.
Its flat order is target, intermediate rows nearest first, then source.
CliqueProduct.lean proves quota_product for any local alternative of
this form. StarQuota.lean now composes these certificates. The interpretation
of certificates as graph moves remains informal. This result
requires the specified rooted structure in G.

The quota replay in clique_product_checks.py exhausts 30,919 boards
at the product budget with target stock below the goal. It checks
21,060 double deliveries and 9,859 gathers for quotas one through
three, including a nonsingleton source.

## Composing the certificates and an exact two-copy family

In StarQuota.lean, Fiber.unpack splits any list of the correct length
at the row boundaries of a template. The proof preserves nonempty
rows and the flat list itself, so a Gather result can be used directly
as the input of a local Play. Fiber.flat_sum relates the two mass
conventions. Consequently star_quota needs only a target fiber,
equal-length donor lists and the total budget. Its StarWin witness
contains either a donor play ending with at least twice the quota,
or a Gather followed by a target play reaching quota. Each matching
transfer in Gather spends a distinct pair at its original donor.
In the first case the final stock permits q matching transfers.
These interpretations still need a formal graph move relation.

Suppose both end rows are singletons, and each of the d intermediate
rows has width one or two. By growth, raising the output allowance
from k to 2k+1 increases the extremal mass by at least 2(k+1).
This covers either width, so the second branch always attains the
maximum. Induction gives A(q) = 2^(d+1) q (narrow_cost).
For two copies joined by a matching, narrow_two therefore gives
the upper bound 2^(d+2) q.

This is exact for the graph with complete consecutive joins and
no edges skipping levels. Number levels i from source zero to target
d+1. Give each pebble weight 2^(i+1) in the target copy and 2^i in
the other. Along either direction of every edge the destination weight
is at most twice the origin weight, so moves cannot increase the sum.
One fewer pebble than the bound, all at the other source, has less
weight than q target pebbles. This lower bound is a paper argument.
check_narrow checks both edge directions and replays the upper bound
on that corner with one pebble restored for all width strings through
length five and q in {1,2,5}. Python numbers levels from the source,
whereas Lean flattens from the target. Reversing the row order in
every copy preserves the matching.

To check the composition from this directory in PowerShell, run

    $env:LEAN_PATH = (Get-Location).Path
    lean -o LayerCapacity.olean LayerCapacity.lean
    lean -o CliqueProduct.olean CliqueProduct.lean
    lean StarQuota.lean
    python -B clique_product_checks.py

## When the distance term becomes exact

SortedQuota.lean proves the sorted formula above. In sorted_cost the
key exchange is local. If the recurrence skips the largest width w
and pays for the next width v, it can instead pay for w and skip v.
Either order doubles the demand once, and w >= v. Recursing on the
tail leaves just the distance term and the option of paying for w.
The theorem scan_le characterizes the resulting maximum by all list
splits. Together with extremal_perm this gives distance_iff for any
original layer order.

Write D = 2^(d+1). For positive q the single-copy threshold equals
D q precisely when every nonempty sorted prefix satisfies

    W_j <= (D - D/2^j) q.

Thus the first such quota is the maximum of 1 and the ceilings of
W_j / (D - D/2^j) for 1 <= j <= d. Every larger quota works too.
For widths (1,13,1,13) the prefix sums are 13,26,27,28 and the
slope gaps are 16,24,28,30. Only the second prefix fails at q = 1.
The threshold is 34 instead of 32. At q = 2 it is exactly 64.

For two copies, distance_two gives StarWin at 2 D q throughout this
range. The corner potential above applies unchanged to arbitrary
widths, giving sharpness under the same graph interpretation. Below
the transition a single-copy obstruction does not establish a
two-copy obstruction at the doubled budget.

After compiling the first two dependencies as above, run

    lean -o StarQuota.olean StarQuota.lean
    lean SortedQuota.lean
    python -B distance_quota_checks.py

The script compares the ceiling calculation against the unsorted
recurrence through depth five on widths in {1,3,9,19,43}. It checks
the preceding positive quota using a losing board and inverse demand,
and replays the two-copy corner at the transition.

## Pooling donor deliveries

PooledStar.lean gives a second strategy alongside gathering. Let P(q)
be the rooted threshold with the given inner widths and m outer vertices.
With n >= 1 donors adjacent to the home copy, pooled_star suffices at

    2 P(q) + (n-1) P(1).

This saves (n-1)(P(q)-P(1)) over star_quota. For fixed widths and n
the eventual slope in q is twice the single-copy distance cost.

For donor i write s_i for the number of pairs swept across matching
edges. Fiber.route finds a local play ending with u_i at its target
such that, with r_i = floor(u_i/2), its initial mass is at most

    s_i + P(r_i+1).

Indeed, if the charge fails, double_or_sweep raises the local output
to at least 2(r_i+1). Initial mass bounds the number of improvements.
If the r_i sum to at least q, run these independent plays and send
their target pairs home. Otherwise concentrate and monotonicity give

    sum_i P(r_i+1) <= (n-1) P(1) + P(q).

Sweeping the original donors thus leaves at least P(q) at home.
The two strategies use separate copies of the initial configuration
in the argument. No pebble is spent twice in either witness.
For example on a single edge with empty home and two donors each
holding (3,1) in source-target order, pooling delivers two. Gathering
delivers one and either donor alone can send only one.

### Exact rooted quota for products of stars

With no inner rows P(q) = 2q + m - 1. Put one at home on each outer vertex
except the first, leaving all other home vertices empty. Give the
first donor 4q-1 on the first outer vertex, one on each other outer vertex,
and zero at its target. Put one on every vertex of every other donor.
This is one below the displayed budget. Gathering yields 2q-1 on
one outer vertex at home. Local routing yields 2q-1 at the first
donor target and one at each remaining donor target. Either strategy
delivers exactly q-1.

In fact no mixed play beats this example. For stars with m and n leaves
(m,n >= 1), rooted at the pair of centers, the exact threshold for q >= 1 is

    2(2q + m - 1) + (n-1)(m+1) = (m+1)(n+1) + 4(q-1).

The upper bound is pooled_star above. For the lower bound, choose one
leaf in each factor. The pair of chosen leaves is the corner. Its only
neighbors are the other two non-root vertices of the chosen square.
Assign credit to a pile of size x by its location.

| Location | Credit |
| --- | --- |
| Corner | x |
| Either neighbor | 2x |
| Root | 4x |
| Outside the square | 4 max(x-1, 0) |

A move from the corner loses two credits and gains two at its neighbor.
Every other legal departure loses at least four credits, even a departure
from an outside pile of exactly two. Any arrival gains at most four.
The configuration above starts with 4q-1 credits, while q at the root
requires at least 4q. The free first pebble outside the square accounts
for the entire difference between the distance bound and this example.

CornerTrap.lean proves this in a relaxation. Replace each vertex by its
location class and stock. Permute the two endpoints to the front, keeping
the same remaining list before and after each move. Every directed graph
move then gives a Play.move, even when both endpoints have the same class.
Play.bound and trap_bound apply to every finite such sequence. In trap_size
the arguments count the *additional* leaves and the additional requested
pebbles, so substitute m-1, n-1 and q-1. The graph-to-list interpretation
and specialization of the upper bound are given here in prose.

The same equality holds if each factor has a universal root and at least
one pendant leaf. Use the spanning stars for the upper bound and choose
pendant leaves for the corner. Even arbitrary additional product edges
away from that corner preserve both bounds. This concerns the specified
root only. For q = 1 it meets the vertex-count lower bound.

After building StarQuota.olean with LEAN_PATH set to the current
directory, run

    lean PooledStar.lean
    python -B pooled_star_checks.py

Check the independent lower certificate and the unrestricted search with

    lean CornerTrap.lean
    python -B corner_trap_checks.py

## A third star via an even-quota certificate

For three stars with positive leaf counts m,n,d, rooted at their centers,
write N = (m+1)(n+1). For q = k+1 the following mass suffices

    (d+1) N + 8k.

At q = 1 this is exact by placing a singleton everywhere except the root.
For general q the slope is sharp by stacking at distance three (weight
each pebble by 2 to the power minus its distance to the root). This
argument leaves the additive constant open. The upper bound also works
for three factors with universal roots by restricting to spanning stars.

### A local lemma independent of the grid

Suppose the root has h neighbors and each of the f remaining vertices
has at least two distinct neighbors in that middle row. Put C(X) equal
to the sum of ceil(x/2) over piles in X. If

    C(board) > f+h+1+4k,

then 2k+2 pebbles can reach the root. Write t for root stock, M for
middle mass and E for the number of far pairs. Far charge is at most
f+E. When E is zero, middle charge is at most h plus the number of
middle pairs, so direct delivery suffices.

Otherwise send all but one far pair to arbitrary adjacent middle
vertices. For the last pair, choose an odd destination if available.
If both choices are even, one stays even. Thus at most h-1 final piles
are odd. Middle charge initially was at most M, so

    M+E+2t >= h+2+4k.

Twice the final delivery is at least M+E+2t-(h-1), hence at least
4k+4 by evenness. For example, with zero at the root, middle stocks
(0,1) and seven at the only far vertex, sending all three pairs to
the first exit delivers one. Switching the last pair delivers two.

### Using both local certificates

On the two-star grid take u to be the better of the preceding play
and the pooled_star strategy. The two exits of (i,j) are (i,0) and
(0,j). The local lemma at k = floor(u/2) gives

    C(board) <= N + 4 floor(u/2).

Pool floor(u/2) from each donor across the third coordinate if their
sum exceeds k. Otherwise sweep all original donor pairs home. Each
donor loses exactly its charge, so total loss is at most dN+4k.
The resulting home mass is at least N+4k, enough by the two-star bound.

RadiusTwo.lean proves the last choice, even_quota, donor_bound and
third_star. The graph interpretation of finish (reordering the two
exits first), the choice of attainable output function and its ordinary
mass guarantee from pooled_star are supplied above in prose. The Python
check implements both plays, including the alternative fixed exit.

With LEAN_PATH set to the current directory run

    lean -o CliqueProduct.olean CliqueProduct.lean
    lean RadiusTwo.lean
    python -B radius_two_checks.py

## Exact inward routing and a family closed under one star extension

Let G have root r, h neighbors and f remaining vertices, each adjacent
to at least two different neighbors of r. Set N = 1+h+f. Fix two such
exits for each far vertex. For every k ≥ 0 we obtain

    π_{k+1}(G,r) ≤ N + 4k
    π_{k+1}(G □ K_{1,d}, (r,center)) ≤ (d+1)N + 8k.

This includes arbitrary incidence patterns, with no rectangular grid
assumption. For example the middle vertices may be the vertices of an
arbitrary multigraph without loops, with one far vertex per edge.
Both one-pebble bounds are exact by the all-singletons-except-root
configuration. The second inequality also holds if the star is replaced
by any graph on d+1 vertices with a universal target.

### The component formula

Use only moves far to chosen exit and middle to root. Make an edge
between the chosen exits for each far pile containing a pair. Include
isolated middle vertices. In each connected component write s for its
order, M for initial middle mass and E for the sum of pair counts on
its edges. The exact output of these restricted moves is

    u = t + Σ floor((M+E)/2),

where t is the root stock. No component can contribute more since
each root arrival costs two units of middle mass. Reserve one pair
per spanning tree edge, assigning every other pair arbitrarily.
Peel leaves, sending the reserved pair to the leaf if its pile is odd
and to the parent otherwise. Only the last vertex can end odd.
Equivalently start with all assignments made and flip one assignment
on the parent edge of each odd leaf. This takes linear time in the
number of vertices and far piles, counting integer operations.

For instance two disjoint active edges each with one pair and zero
middle stock give zero, though pooling across components predicts one.
Additional graph edges or unrestricted moves could improve the result.

### Two estimates from one routing

Write v = floor((M+E)/2). For s ≥ 2,

    M + 2E ≤ 2(M+E) ≤ 4v + 2 ≤ 4v + s.

A singleton has E = 0 and M ≤ 2v+1. Summing and allowing one odd
pebble per far pile bounds total mass by N-1+4u. Thus the ordinary
quota follows directly. This threshold is sharp for the restricted
moves when f > 0. Place 4k+3 on one far vertex, one on every other
far vertex and one on each middle vertex except its two exits.
The mass is N-1+4k and the component formula gives k.

For rounded charge C, a component with s ≥ 2 satisfies

    C(middle) + E + min(1,v) ≤ M + E + 1 ≤ 2v + s.

For a singleton use ceil(M/2) ≤ v+1 and min(1,v) ≤ v.
Far charge is at most f + Σ E. Put V = Σ v. The savings sum to
at least min(1,V), giving

    C(board) ≤ N-1 + ceil(t/2) + 2V - min(1,V)
             ≤ N + 4 floor((t+V)/2).

Apply third_star from RadiusTwo.lean with this u. Either the donor
outputs send k+1 across the matching edges, or the sweep loses at
most dN+4k and leaves at least N+4k at home. The same component
algorithm then finishes. No assumption on the other roots of G is
needed.

### Verification scope

ExitForest.lean uses only Init. Route.upper and optimal prove the
leaf recursion bound and attainment. The parent selector can use a
fixed tree in leaf removal order. Block records the mass balance
after reserving tree pairs. Theorems quota and donor prove the two
estimates given these blocks and the far rounding inequalities.
Constructing components from graph adjacency, interpreting moves,
and instantiating third_star with a vertex ordering remain on paper.
The Python implementation constructs the forest, replays its splits
and compares against every pair split on small multigraphs.

    lean ExitForest.lean
    python -B exit_forest_checks.py

## Exact quotas from the minimum number of exits

Let a root have h neighbors and f > 0 far vertices, each with at least
d ≥ 2 distinct neighbors in the middle row. Write N = 1+h+f. Then

    π_{k+1} ≤ N + max(2k, 4k+2-d).

Equality holds if some far vertex has total degree d and all its
neighbors are middle vertices. Other vertices can have extra edges.
In particular this computes the rooted quota for every two-layer
incidence graph of a hypergraph with minimum edge size d. For inward
moves alone, equality only needs a far vertex with exactly d exits.

For a product of two graphs with universal roots, a pair of non-root
leaves gives a degree-two corner, recovering N+4k. Larger exit counts
matter even for small quotas. With five exits per far vertex, the first
three thresholds are N, N+2 and N+5.

### Two alternative schedules

Put p = d-1. There are E far pairs, M initial middle pebbles, and t
pebbles at the root. Each pair has a mask of permitted destinations.
Suppose both schedules fail to exceed k including root stock.

1. Prefer an odd destination on each move. If fewer than d middle
   piles are even, an odd exit exists, so the even count increases.
   Otherwise it drops by at most one. Thus at least min(p,E) piles
   finish even. Pairing the final middle piles gives

       M + E + min(p,E) ≤ h + 2(k-t).

2. Greedily match masks with intersecting exit sets until the remaining
   masks are pairwise disjoint. Send each matched pair of masks to a
   common exit. For each remaining mask choose an initially odd exit
   if possible. With a matches, b such odd hits and r remaining masks,
   E = 2a+b+r. The a double arrivals preserve parity. The b hits use
   distinct vertices. Thus if the middle initially has L pairs, then
   L+a+b ≤ k-t. The r masks require at least dr initially even piles,
   so M ≤ h+2L-dr.

If r = 0 then E ≤ 2(k-t). The first schedule bounds M+2E by
h+2(k-t)+max(0,2(k-t)-p). This suffices since -p ≤ 1-p.

If r ≥ 1, the second schedule gives

    M+2E ≤ h + 4(k-t) - 2L - 2b - (d-2)r
         ≤ h + 4(k-t) + 2-d.

Adding t and allowing one leftover per far vertex proves the claim.

### Sharpness under arbitrary moves

Start with one pebble at every non-root vertex and add 2k at one
middle vertex. Root stock plus the number of pairs off root never
increases, so delivery is at most k. For the other branch, place
4k+3 at the degree-d corner, zero on its neighbors and the root, and
one everywhere else. Give corner pebbles credit one, neighbor pebbles
two and root pebbles four. Elsewhere only pebbles beyond the first
earn credit, four each. Each legal move spends at least what it earns.
Initial credit 4k+3 rules out delivery of k+1. The two masses are
N-1+2k and N-1+4k+2-d respectively.

ExitQuota.lean proves greedy routing with explicit Boolean masks and
the threshold arithmetic given a Packing certificate. The construction
of this particular packing and its interpretation as moves are paper
arguments. Obstruction.lean below proves both bounds via Graph.Reach.
CornerTrap.lean proves the second obstruction
for arbitrary degree in the relaxed move model. The Python test replays
both schedules and independently maximizes over all moves, including
moves out of the root, on small incidence graphs. It checks both the
threshold boards and a maximizing obstruction for each graph and quota.

    lean ExitQuota.lean
    lean CornerTrap.lean
    python -B exit_quota_checks.py

## Exact inward delivery on an individual board

Write E for the number of far pairs, L for the initial middle pairs,
and O for the number of odd middle piles. Build a graph with E+O vertices.

* Make one token per far pair, labelled by its set of possible middle exits.
  Keep separate copies even when the labels coincide.
* Make one token labelled {v} for each initially odd middle vertex v.
* Join distinct tokens exactly when their labels intersect.

If the matching number is ν, the maximum final root stock under inward
moves is **t + L + ν**. Here every far vertex has at least one exit.
All far pairs can be sent before collecting middle pairs since sending
extra arrivals cannot reduce the output. Reserve L middle pairs. At each
exit, pair up the remaining arrivals, including the possible singleton
token. These pairs form a matching. Conversely send both endpoints of
each matching edge to a common exit. Singleton tokens already sit there.
Place uncovered tokens anywhere allowed. For a maximum matching their
labels are pairwise disjoint, so there is no further gain.

For example take middle piles (1,1,0), two far piles of size two and
exit sets {0,1}, {0,2} in that order. Pairing the far tokens together
gives one delivery. Greedy routing with the smaller index breaking ties
also sends both to 0. Matching each to a singleton sends them to 1 and 0
respectively and gives two deliveries.

This also supplies the packing used above. Take any maximal matching.
Count far-far edges as doubles and far-singleton edges as singles.
Every uncovered far token avoids all uncovered singleton exits, but it
may meet a **matched** singleton exit. To obtain the stated space bound,
first take a maximal matching on far tokens alone, then match surviving
far tokens to available singletons. The surviving far masks were already
disjoint, so no uncovered far mask meets a matched singleton either.
This order matters for the certificate even though it can lose output.

TokenMatching.lean proves the quota equivalence for lists of nonempty
exit labels using a ledger of currently odd exits. Route.extract keeps
a witness token for each ledger entry. Matching.realize processes each
matched pair together, including when its exit is already odd. The
translation from boards to tokens and the connection to the Boolean
masks in ExitQuota.lean remain paper arguments. The theorem concerns
inward routing only.

## Exact compression for binary pile sizes

For a far pile with n pairs and d distinct exits, d positive, set

    k = max(0, floor((n + 1 - d)/2))
    r = n - 2k

Keep r tokens and add k to the final output. This leaves at most d
tokens per pile. For n at least d the remainder is d or d-1 according
to parity.

Fix all other destinations. While more than d tokens remain, some exit
receives at least two from this pile. Removing two there costs exactly
one delivery regardless of the background stock. Before the last removal
there are r+2 > d tokens whenever k is positive. Conversely, restore
all 2k arrivals at any one allowed exit to gain exactly k. Thus the
optimum shifts by k for every fixed background. Maximizing over the other
destinations preserves the shift, so the reductions compose even for
overlapping masks. BatchCompression.lean proves the single-pile quota
equivalence and cutoff. The theorem compress_all now proves composition.
For every quota q, the original instance attains q plus the sum of
credits iff the reduced instance attains q. Routes records the individual
destination lists before concatenating them. The scored exit list must
be duplicate-free and contain every allowed exit. Each mask is nonempty.
Repeated entries in a mask are sound but give a weaker cutoff, so use
distinct entries to match the Python solver.

The step lemma strips two equal destinations from the first pile while
preserving the entire tail route. Conversely it prepends two copies of
any allowed exit. After all such steps, chooseHead absorbs the retained
destinations into the background stock. Induction on the tail applies
because its hypothesis quantifies over every background.

An independent parity DP toggles one allowed bit per token. Each reachable
final bit vector wastes exactly its Hamming weight in unpaired arrivals
and stock combined. Thus minimizing that weight maximizes deliveries.
For E exits and N tokens this takes at most O(N E 2^E) bit-mask transitions.
The tests compare both sides of compression and replay the solver's
counts on all 84 unordered triples of nonempty masks on three exits,
four token counts per pile (0, 2, 5, 6), and all eight starting parities.

The bound is sharp for this rule. Give each of d exits one pebble and
take n = d, with d at least two. Sending one to each delivers d.
Keeping d-2 and crediting one delivers at most d-1.

The standard-library solver compressed_route returns destination counts
per pile. Its blossom search takes cubic time in at most the sum of
distinct exit counts per pile plus the number of odd middle piles,
after graph construction. Arithmetic on pile sizes still depends on bit
length. Only the compatibility wrapper optimal_route expands the schedule.
Two-pile checks enumerate destination multisets and replay the expanded
certificates. A separate 101-digit case checks the compact certificate.

The matching checks compare with brute force on every
six-vertex simple graph and every multiset of up to four nonempty masks
on three exits for every starting parity pattern.

    lean BatchCompression.lean
    lean TokenMatching.lean
    python -B token_matching_checks.py

### Exact pooling of overlapping exit sets

Work in the inward routing model above. Count a far pair as one token.
For a nonempty set S of d live exits, collect the piles whose current
mask is exactly S. Let n be their total token count. If n is at least
d-1, replace S by one exit holding n plus the sum of its stocks, delete
the collected piles, and project all remaining masks onto the new exits.
This preserves the optimal number of root deliveries.

To see why, fix all outside choices first. Write b for the resulting
stock vector on S, including outside arrivals. The pooled contribution
floor((sum b + n)/2) bounds every split by conservation. Choose a final
exit, give one token to each other odd exit and send the balance to the
final exit. This makes every other stock even, attaining the bound.
The split is feasible across piles because every collected token can
reach every member of S. Conversely every projected outside choice lifts
by choosing any legal representative in its block. The argument works
for every such lift, so maximizing over outside choices preserves equality.

BatchCompression.lean proves output_bound, pool_witness and pool_iff for
one aggregate batch. universal_pool proves necessity for a guarantee
uniform over backgrounds. With one pebble on each exit, each token
adds at most one delivery, whereas the pooled prediction exceeds n
when d >= n+2. The graph projection and lifting argument is on paper.

Repeat until no group qualifies. Each step consumes at least one active
pile, even for a singleton mask. Every remaining group on d exits has
between 1 and d-2 tokens, so all remaining masks have size at least three.
In particular, a connected system of active two-exit piles collapses
to a single exit. Larger masks can also disappear through projection.
For example, give one token each to {0,1}, {0,2,3}, {1,2,3}. After
merging {0,1} the last two masks agree and together pay for the final
three-way merge. With just one of those last two piles the same argument
would fail.

pooling_checks.py records a legal original destination per live choice.
It solves the residual instance by matching and expands merges in reverse
order. At expansion time a child's saved stock already includes its own
earlier merges. Only arrivals from the residual solver and later merges
need to be added. This order prevents double counting. Token counts stay
compact even during expansion. Repeated scans of live masks can be costly
when few exits merge. The routine is a separate solver for comparison.

The tests replay counters against the original masks and compare with
the parity DP on all unordered triples of nonempty masks on four exits,
all 16 stock parities and four ordered token profiles. They also check
the cascade above and a partial contraction with a 101-digit batch.

    lean BatchCompression.lean
    python -B pooling_checks.py

### Pooling with known stock parities

Fix outside arrivals and write B for total stock, P for the sum of the
individual pair counts and O for the number of odd stocks. For n batch
tokens on a nonempty mask the exact optimum is

    min(P + n, floor((B + n)/2)).

Each token creates at most one pair. Repairing odd stocks first realizes
that rate up to O tokens, after which every two additional tokens make
one pair. Since B = 2P + O, pooling loses exactly floor(max(O-n,0)/2)
deliveries. Thus O <= n+1 is necessary and sufficient for equality.
BatchCompression.lean proves optimal_split, exact_quota and parity_pool_iff.
The theorem pool_after_arrivals gives a sufficient test before routing
by charging each outside arrival at most one new odd stock.

The Python solver sharpens this charge. Let E be the currently even
children in the proposed block. For each outside mask T with k(T) tokens
let A(T) be its intersection with E. Add to the current odd count

    min(size of union of A(T), sum over T of min(k(T), |A(T)|)).

Indeed each newly odd child needs a distinct arriving token. Assign one
such token to each child and count by source mask. Both bounds hold for
every lift, so a result at most n+1 permits the same quotient as above.
The cover argument below strengthens this refinement. The lifting argument remains a paper proof.
The additional scan can take quadratic time in the number of groups
per round even with bounded mask sizes.

For example one token on all five exits with stocks (1,0,0,0,0) suffices
to pool when the only other token can choose any of the four even exits.
Conversely, with stocks (1,1,0,0,0) and one token on each of {0,1,2}
and {2,3,4}, pooling the first mask on current parity alone predicts two
deliveries by sending the second token into the block. That arrival
creates a third odd stock, and the true optimum is one.

### A minimum cover for outside arrivals

Join each outside group T to the initially even exits it can reach
inside the proposed block. Pay k(T) to select a group or one to select
an exit. A cover selects at least one endpoint of each edge. For any
such cover of cost C, the final odd count is at most O + C.

In BatchCompression.lean, reserve the initially odd exits and the
selected exits via the predicate p. The initial reserve is O plus the
number of selected exits. Record one row per outside group, counting
only arrivals inside the block. An unselected group's row vanishes
outside the reserve by the edge condition. A selected group's row sums
to at most k(T). Thus each row satisfies Covered.step. The theorem
covered_bound controls the reserve after all rows and pool_of_cover
gives a split attaining the pooled quota whenever O + C <= n + 1.
Lean assumes these row conditions. The graph construction and search
are implemented and tested in Python.

The old union bound pays for every incident exit. The old sum bound
can select each group or all its neighbors, whichever costs less,
paying for shared exits only once. An optimal cover therefore improves
or ties both. For example, take one token on each of {0,1,2}, {0,3},
{0,4}, {1,2} and zero stocks. For the first block both old bounds
give three. Selecting exit 0 and group {1,2} costs two, enough to pool.

minimum_cover searches alternating paths from unsaturated groups.
At termination select unreached groups and reached exits. Every edge
from a reached group goes to a reached exit. Every reached exit is
matched to a reached group, and every unreached group is saturated.
Hence the matching size equals the cover cost. Any cover pays for
every matched edge within its endpoint capacities, proving minimality.
This optimizes the cover bound only. Forced extra arrivals may change
parities again.

With g outside groups, e incidences and d initially even exits, each
search takes O(g + e + 1) expected time using hash tables. At most d
augmentations and one final search suffice per candidate after building
the graph. The solver skips search when the cheap bounds decide the
test. Run python -B pooling_checks.py to check feasibility and equal
cost on all 512 three-by-three graphs with 64 capacity profiles each,
as well as the end-to-end parity and lifting tests.

### Forced groups and component parity

Fix a candidate mask M. Temporarily set aside the groups whose masks
equal M. Call a remaining group forced if its mask lies inside M.
Join exits in each forced mask and keep isolated exits as singleton
components. We can count forced arrivals first because the stocks used
by the pooling test depend only on the sum of the arrival vectors.

In component C let O count initial odds, K count forced tokens, and B
be O plus the minimum cover cost for forced groups against initially
even exits. The number of odds after these groups is at most B and
has parity O + K by stock_split. Hence use

    b(C) = B - ((B + O + K) mod 2).

For example, on three odd exits a forced token on the first two leaves
exactly two odds. One token with full access now suffices to pool.
The original cover charges three initial odds and misses this case.

Give C exactly |C| - b(C) slots. Connect each optional group touching
C to every such slot. A cover pays the token count for a group or one
per slot. Charge all slots for each component whose slots are fully
covered. In every other component an uncovered slot forces every
incident group to be paid. Charge just the actual optional arrivals
there. Summed over these components each paid group contributes at
most its token count, even when it touches several components. Thus

    final odds <= sum_C b(C) + optional cover cost.

Take the minimum with the original cover, which retains information
about individual destinations lost when slots are shared. Slot count
is at most |M| regardless of token counts. The optional graph can have
as many as |M| edges per group. The solver skips this refinement when
the original test succeeds or there are no forced groups.

BatchCompression.lean proves forced_cap, Components.bound and
pool_of_components for lists concatenated in component order. The
caller supplies the forced mass identities, covers and local charges.
Python constructs the graphs and computes the costs. Running
python -B pooling_checks.py checks all 6,552 choices of two distinct
outside masks on three exits plus an escape vertex, one to three
tokens per group and binary initial stocks. The combined bound
strictly improves the original cover in 1,365 cases. This counts
bound improvements, including ones that do not change a pooling
decision. The independent oracle enumerates every reachable parity.

## Exact worst parity for laminar forced groups

Process forced masks in increasing size. Join the blocks hit by each
mask, adding their widths W, masses T and odd-count bounds B. For k
tokens replace the bound by

    U = min(W, B + k)
    B' = U - ((U + T + k) mod 2).

Each token flips one parity and the resulting odd count has parity
T + k. This works in any order because arrivals commute. Take the
minimum with the component cover before constructing optional slots.
Reducing a bound by d adds d slots, which can always be bought for d,
so the combined certificate cannot worsen.

For laminar masks (every pair nested or disjoint), the recurrence
alone is exact before optional arrivals. Each new mask contains every
block it touches, so independent maximizing child routes can be
combined. Starting from B odds, flip distinct even exits until tokens
run out or all W exits are odd. In the latter case send the surplus
to one exit, losing exactly its parity. This attains B' and proves
the induction from singleton stocks. Crossing masks can deny access
to an even exit in a joined block, so only the upper bound is used.

For example, start with four odd exits. Give each of the first three
one forced token, then send one token anywhere among those three.
Exactly two exits remain odd including the fourth. The former
component test permits four. One further full-access token therefore
passes the new pooling test. The bridge test enumerates 1,296 binary
stock and token-count cases, matching the exact maximum in all and
certifying 54 additional one-token pools.

BatchCompression.lean proves the upper bound (Hierarchy.bound),
optional charging (hierarchical_charge) and aggregation (pool_of_blocks).

Runs.sharp proves attainment for a fixed laminar plan. A stock
leaf fixes initial piles, a join concatenates disjoint blocks,
and a batch distributes its budget over its child. Given any
legal run, the theorem constructs another run whose odd count is a
Hierarchy bound for every run of that plan. Runs.maximum extracts
the inequality. Equal total mass makes this witness a minimizer
of available pairs by stock_split.

The construction in fill_even gives one token to each even pile
while possible and leaves all surplus at the last pile. Children
can be optimized independently before their parent batch.
Conversion from masks to a tree remains outside Lean. Nest each
mask under its smallest strict superset, adding singleton leaves for
uncovered exits and stacking repeated batches on the same block.
Crossing masks can lose information when merged because a batch
may then see exits it could never reach.

Run python -B laminar_checks.py to replay deliveries and compare
with component_bound and exhaustive parity search. The 79,920
comparisons cover all families of three distinct laminar masks on
four exits, binary stocks and one to three tokens per mask. The
oracle processes larger masks first to check order independence.

## Exact local parity with optional arrivals

Fix a candidate block and omit its own batch. Ignore disjoint batches.
Each remaining token chooses an allowed local exit or, if its mask
extends outside the block, may escape. Outside destinations have no
capacity constraints, so forgetting their identities preserves exactly
the possible local outcomes. Let M be local initial mass plus the
number of retained tokens. A run ends with piles x and a escapes,
where sum(x) + a = M. Write O(x) for the number of odd piles.

Make two copies of the local problem. Add one pebble to each real
exit in each copy and use **one shared empty exit** for all escapes.
For independent outcomes (x,a) and (y,b), the total pair count P obeys

    2P = 2M + O(x) + O(y) - ((a+b) mod 2).

Indeed twice the pairs at a real exit with original total t equal
t + (t mod 2). The shared exit contributes a+b rounded down to even.
Thus P is at most M plus the maximum local odd count. Copying any
maximizer twice attains equality. Both projections of every optimum
maximize local odds and their escape counts have the same parity.
Separate escape exits could lose a pair for two odd escape counts.

BatchCompression.lean proves mirrored_identity, mirrored_threshold
and mirrored_project for any fixed-mass outcome relation.

### One copy suffices for a pooling decision

Keep the extra pebble on each real exit and put s in {0,1} pebbles
on the escape exit. For a fixed route let P_s count the resulting pairs.
Then

    2 P_s = M + O(x) + s - ((a+s) mod 2).

To test whether any route exceeds a limit L, take q = L+1 and
s = (M+q) mod 2. The target M+q+s is even, so rounding down to an
even number preserves the comparison with that target. Thus O(x) >= q
exactly when 2 P_s >= M+q+s, route by route.

Write S_s for the optimal pair score. Each U_s = 2 S_s + 1 - s - M
bounds the maximum odd count from above with slack at most one.
The two bounds have opposite parities, so their minimum is exact.
If no token can escape, U_1 alone is exact since a is always zero.

BatchCompression.lean proves seeded_identity, seeded_threshold and
seeded_maximum. The last theorem assumes attained optimal pair scores.
The Python matching solver remains outside the proof. In pooling_checks.py,
seeded_bound discards initial pairs and adjusts M accordingly. It calls
compressed_route with twice each token count as far stock. If one copy
has n compressed tokens and odd augmented real piles combined, the
matching graph has n+s vertices, down from 2n in the mirrored construction.
With a decision
limit, odd_bound tries inexpensive sufficient bounds first. With only
optional batches the cover already gives equality since each matched
even exit can receive one token and all others can escape.

For example, on stock (1,1,0,0) give one token each to {0}, {1,4}
and {0,1,2}, where 4 is external. The component bound allows three
odds. The singleton turns exit 0 even, the optional token can only
preserve or spoil exit 1, and the last token can add at most one odd.
Two are attainable by escaping and restoring exit 0. This certifies
pooling a one-token full block. The same argument works for any
number of optional tokens.

Run python -B pooling_checks.py for this regression and 4,096 direct
comparisons with exhaustive parity search on two crossing forced
masks and two optional masks, including zero counts.
Each comparison also tests limits one below and equal to the optimum.

### A certificate-free quota in the token model

TokenMatching.lean now proves exit_quota independently of the Packing
assumption in ExitQuota.lean. Bank every middle pair and all root stock.
Let O be the number of odd middle piles, represented by distinct singleton
tokens, and E the number of far pairs, each with at least d >= 2 exits.
For h middle vertices and a remaining target of k+1, it suffices that

    O + 2E > h + max(2k, 4k+2-d).

In fact, saturate builds a maximal matching by inserting one mask at a
time. Its unmatched masks are disjoint. If the token widths are w_i,
capped gives a single route scoring g pairs such that for every cap c,

    sum_i min(c,w_i) <= h + 2cg.

Indeed the unmatched masks use at most h exits and every matched pair
costs at most 2c. Matching.realize delivers at least the matching size.
If g <= k and E > 2k, cap d gives O + d(E-2k) <= h. Subtracting
(d-2)(E-2k) from both sides yields O + 2E <= h + 4k+2-d.
For E <= 2k, prefer_hits leaves at most h - min(d-1,E) odd exits,
so failure gives O + 2E <= h + 2k + max(0,2k-d+1).
This proves the stated test. GraphRouting.lean translates these routes into graph moves.

For mixed widths, sort increasingly and let r be the longest prefix
whose sum fits in h. The best lower bound from all caps is the ceiling
of (number of tokens minus r)/2. The prefix contributes at most h and
each remaining token at most c, proving one direction. If a next width
exists, cap at that width. The first r+1 terms already exceed h and
every later term equals the cap, proving the reverse after rounding.
For h=4 and widths (1,4,4,4), this forces two pairs even though cap one
alone forces none. The bound can be loose when narrow masks overlap.

Run python -B token_matching_checks.py to compare sorting against all
caps on 5,004 profiles and check the bound against exhaustive routing
on 2,640 instances. In 2,861 profiles the bound exceeds the one from
capping at the smallest token width.

### From exit masks to graph moves

GraphRouting.lean uses boards indexed by natural vertex labels and any
directed adjacency relation. Reach.step removes two pebbles and adds
one along an edge. The unchanged board in this rule can include stock
at either endpoint. The frame lemma lifts a whole execution through
addition of arbitrary reserve stock.

A Supply splits the board additively into packets. Each packet must
be able to end with exactly one pebble at any requested exit of its
mask, and each exit must lead to the root. The far and middle lemmas
give packets from a far pair and a middle singleton respectively.
Splitting into packets prevents double spending even for repeated
masks. Permuting tokens transports their supplies along with them.

Graph.realize proves the exact final board for a Route by induction.
A miss adds the new singleton to the ledger. A hit finds a second
pebble at the same exit and pays for a root move. Graph.quota then
delivers the token bound above with any reserve left intact. Applying
it to a particular product still requires exhibiting the supply.

The strict inequality is sharp for every h >= d >= 2 and k >= 0 on
directed two-layer graphs. If d <= 2k+2, put 2k+1 far pairs behind
one common set of d exits and one singleton at each other middle
vertex. Only the common exits can score, giving exactly k pairs.
The mass O + 2E is h + 4k+2-d. If d >= 2k+2, put a singleton at
every middle vertex and k far pairs behind the common exits. Each
arrival can score at most once and distinct exits attain k. This
gives mass h + 2k. Extra edges in an undirected product could allow
other strategies, so these examples concern the directed model.

With LEAN_PATH set to the current directory, run
`lean -o TokenMatching.olean TokenMatching.lean` then
`lean GraphRouting.lean`. Run `python -B graph_routing_checks.py` for
379,080 boards with two far vertices, 2 to 4 middle vertices, all
nonempty exit masks up to swapping far vertices, middle piles 0 to 2
and far piles 0 to 5. Exhaustive directed moves agree with matching
plus banked pairs throughout. For minimum width at least two, the
quota certifies 76,028 positive residual optima and equality occurs
2,700 times at the first unattainable residual target.

### Exact threshold for each directed two-layer graph

Fix h middle vertices pointing to the root and f > 0 far vertices
pointing only to middle vertices. Let d >= 2 be the minimum far
outdegree. For k >= 0 the largest size failing to deliver k+1 is

    B(k) = f + h + max(2k, 4k+2-d).

Placement.lean proves sufficiency above B(k) using Graph.placement.
Each list contains one label per pebble. split_pairs decomposes it
pointwise, with no ordering assumption. Bank b middle pairs by legal
moves and leave at most f far singletons untouched. For b <= k the
remaining token mass exceeds the quota for k-b because

    B(k) - 2b >= B(k-b).

The frame preserves the bank and all other reserves. If the root
already holds a <= k pebbles, use B(k)-a >= B(k-a) on the rest.

For necessity, choose just one far vertex of degree d and place a
singleton at every far vertex, including this one. Add the far pairs
and middle singletons of the preceding sharpness construction there
and on the middle layer respectively. No other far vertex can move.
Thus the lower bound works for every fixed family of neighborhoods,
even with arbitrary overlap. The next section formalizes this direction as well.

For K_m square K_n (Cartesian product, m,n >= 2), direct moves
toward a corner. Its row and column give h = m+n-2 and each of the
(m-1)(n-1) far vertices has two exits. Hence mn + 4k suffices for
k+1 even using only distance-decreasing moves. At k=0 this proves
the product bound since one pebble per nonroot vertex is immobile.
For larger k the directed lower bound need not survive extra edges.

After building GraphRouting.olean, run lean Placement.lean with
LEAN_PATH set to the current directory. Run python -B placement_checks.py
to compare the obstruction and all placements of size B(k)+1 with
exhaustive directed moves for k = 0, 1, 2. The search uses 2 through
5 middle vertices and up to 3, 3, 2, 1 far vertices respectively,
up to permutation of the far vertices.

### Exact quotas with extra directed edges

Obstruction.lean proves both directions in a single theorem,
`Pebbling.Token.Graph.Obstruction.exactQuota`. Take a root r, a corner c,
its d exits E, the other middle vertices M and the other far vertices F.
Require d ≥ 2, arcs from every middle vertex to r, and arcs from each
far vertex (including c) to at least d distinct middle vertices.
Allow every additional arc on these N vertices except arcs from c to
vertices outside E. In particular, incoming arcs to c are unrestricted.

For every k ≥ 0 the least mass guaranteeing k+1 at r is

    N + max(2k, 4k+2-d).

Indeed, `encode` converts each layer of an arbitrary board to the list
of pebble labels needed by `placement`. Root stock t stays in the
reserve. When t ≤ k, replacing k by k-t reduces the required mass by
at least t. For the converse, `sharp` gives a board one below threshold
with no successful Reach sequence. Both branches put the extra stock
at c. When d ≥ 2k+2, the pair count suffices. Otherwise the corner
credit applies. Even an incoming move from outside E loses at least
four credits at its source and earns only one at c. The local check
in `monotone` compares both endpoints against the same residual board,
so even a loop needs no distinct-endpoint assumption.

For a product with universal roots and a pendant nonroot vertex in
each factor, take their pair as c. Each far pair has the two coordinate
exits. The formula gives N+4k even after adding arbitrary directed
arcs with tail different from c. The product identification here is
by hand. The Lean theorem takes the vertex partition and arcs as input.

After building TokenMatching and GraphRouting as above, with LEAN_PATH
set to the current directory, run

    lean -o Placement.olean Placement.lean
    lean Obstruction.lean
    python -B obstruction_checks.py

The independent move search checks k from 0 through 2, d from 2
through 5, and zero or one vertex each in M and F, up to seven
vertices total. On the sparse graphs it checks all 435,322 placements
at threshold across 19 graphs. On the densest loopless graphs it
checks all 36 proposed obstructions, allowing moves out of r.
Adding arcs preserves successful plays, so the two extremes cover
all intermediate arc sets for those parameters.

### Cartesian products rooted at universal vertices

ProductRoot.lean formalizes the product identification above. In each
factor label the root 0, distinguish a nonroot 1, and list all remaining
vertices without repetition in A or B. Thus m = |A|+2 and n = |B|+2.
Code supplies any numbering of coordinate pairs with left inverses.
The relation cart changes exactly one coordinate along a factor arc
(allowing loops if present) and restricts both endpoints to the grid.

* ProductRoot.upper requires only arcs from each nonroot to 0 in its
  factor. Every board of mass at least mn + 4k can deliver k+1 to (0,0).
  The masks at (i,j) off both axes are [(i,0),(0,j)]. The proof checks
  their distinctness, the Cartesian edges, and the disjoint enumeration
  of the grid before applying Obstruction.upperQuota.
* ProductRoot.lower requires only that arcs leaving 1 in either factor
  go to 0. It gives a supported board of mass mn + 4k - 1 that cannot
  deliver k+1. Indeed (1,1) can send only to (1,0) and (0,1), so the
  corner credit applies to the full product move relation.

Together these give the exact rooted quota when both hypotheses hold.
At k = 0 the upper bound alone proves the rooted Graham inequality
for universal targets. Each factor has rooted number equal to its
order by pigeonhole and the immobile placement. This argument does
not cover arbitrary target pairs in graphs with a universal vertex.

After building Placement.olean as above, run with LEAN_PATH set to dot

    lean -o Obstruction.olean Obstruction.lean
    lean ProductRoot.lean
    python -B product_root_checks.py

The search enumerates every labelled simple undirected factor with
universal root 0, using both orientations of every product edge.
It tests all boards at the upper bound and every pendant pair's
concentrated obstruction one below it. The four rows count ordered
factor pairs with quota, winning boards and losing witnesses.

| orders | k | cases | wins | traps |
| --- | --- | ---: | ---: | ---: |
| 2 by 2 | 0–2 | 3 | 655 | 3 |
| 2 by 3 | 0–2 | 6 | 30186 | 6 |
| 2 by 4 | 0–1 | 16 | 454584 | 12 |
| 3 by 3 | 0–1 | 8 | 911200 | 8 |

### Discounted singletons at arbitrary distance

Fix root r, stack vertex c distinct from r and a set S avoiding both.
Give a pebble at x integer weight w(x), with w(c) = 1, but charge
only for pebbles after the first at vertices of S. On an arc x → y
require w(y) ≤ 2w(x), strengthened to w(y) ≤ w(x) when x belongs
to S. Removing two pebbles then pays for every possible arrival,
even if it consumes the uncharged singleton. Discounted.lean proves
this local inequality and applies Obstruction.monotone to arbitrary
plays. With q positive and w(r) positive, place q w(r) − 1 at c
and one on each vertex of S. The rooted q-pebbling number is at least

    q w(r) + |S|.

For fixed c and S charge a walk one per departure outside S and
zero per departure inside S. The theorem walkBound gives
w(r) ≤ 2^d for every walk of cost d from c to r. Conversely take
the shortest costs from c as levels, assigning unreachable vertices
the graph order. Appending one edge proves the level inequality
for reachable tails. For unreachable tails it follows from the cap
since a shortest simple path costs at most the order minus one.
By levelCost, powers of two of these levels attain the upper limit
whenever r is reachable. Thus the 0-1 BFS in discounted_checks.py
optimizes over all admissible weights for each subset. The subset
enumeration itself is exponential.

#### Exact optimum within this certificate family on P₃ × K₁,ₗ

Index rows by 0,1,2 along the path and columns by the center and
ℓ ≥ 1 leaves. Root at the center of row 0. Write N = 3(ℓ+1).
The best lower bound above is

    max(2q + N − 2, 4q + N − 4, 8q + 2(ℓ − 1)).

Here is a proof by shortest cost d. Every source pays for its first
departure and ordinary distance is at most three.

* For d = 1 take all N − 2 available singletons.
* For d = 2 the source cannot be adjacent to the root. At least two vertices besides c and r must be charged. There
  are two internally disjoint paths to the root. From a leaf
  column use the routes switching to the center at the initial
  and final rows. From the bottom center use the center column
  and a detour up any leaf column. Each path needs a charged
  interior vertex. Equality follows from a bottom leaf source
  with exactly its two neighbors excluded from the available set.
* For d = 3 only a bottom leaf source works. Every interior
  vertex of the rectangle on its column and the center column
  lies on a three-edge shortest path, hence must be charged.
  In each other column at most two vertices can be free, since
  going via the bottom center and up that column would otherwise
  cost only two. Take the top two in every other column free.
  In top-to-bottom order assign levels (2,1,0) to the source
  column, (3,2,1) to the center, and (3,3,2) elsewhere.
  Along each edge the increase is at most one and from any
  free vertex it is at most zero. This realizes the third term.

This optimizes the stated inequalities only. Matching upper bounds
for unrestricted pebbling would require a separate routing argument.

With Obstruction.olean built and LEAN_PATH set to dot, run

    lean Discounted.lean
    python -B discounted_checks.py

For q = 1,2 the script checks every generated witness by unrestricted
move recursion on all 32 loopless labelled digraphs of order three
where every vertex reaches zero, and all 38 connected labelled simple
graphs of order four (256 and 912 witnesses respectively, counting
multiplicity). It also checks the formula by subset optimization for
one through four leaves at both quotas. The product calculation is proved on paper below.

### Optimizing all singleton sets by minimum cut

Discounted.lean now proves levelDual and weightDual. For fixed c,S
and threshold k, every walk to r costs at least k iff there are levels
in [0,k] with l(c)=0, l(r)=k and the departure inequalities above,
iff admissible weights attain 2^k at r. Taking the minimum walk cost
capped at k avoids any reachability assumption in these equivalences.

For n vertices fix c and k and minimize the number of charged vertices
outside {c,r}. Use source-side membership of node X(x,i) to encode
l(x) ≥ i for 1 ≤ i ≤ k. Hard arcs of capacity n force X(r,k) in,
X(c,1) out and X(x,i) ⇒ X(x,i−1) for i > 1. For each x,i add a gate G(x,i).

* Each arc x → y forces X(y,i) ⇒ G(x,i).
* For i > 1 force G(x,i) ⇒ X(x,i−1).
* For x outside {c,r} add a unit arc G(x,i) → X(x,i).

In a cut respecting hard arcs, every successor level is at most
l(x)+1. Whenever some successor is higher, the gate at l(x)+1
forces payment of one unit for x. All other eligible vertices may
be free. Conversely given feasible levels, put a gate in exactly
when a successor meets its threshold. This pays once per rising
tail outside {c,r}, at most n−2 in total. Thus a cut of cost ≥ n
means infeasibility and otherwise the optimum free count is n−2
minus the cut value. Sharing the gate prevents charging per edge.

With m arcs the network has O(nk) nodes and O((m+n)k) arcs.
For feasible thresholds the integral flow takes at most n−2
augmentations. When all vertices reach r, ordinary distance bounds
k by n−1. Maximizing over sources and thresholds gives a polynomial
algorithm for the whole family at every positive quota. A returned
set may exceed the requested distance, which only improves its bound.

### Exact profile for P_h times a star

Take h ≥ 2 rows and ℓ ≥ 1 leaves, root at the top center, N=h(ℓ+1).
For 1 ≤ k ≤ h the maximum free count over all sources is

    F(k) = N − 2k − (ℓ−1) max(k−2,0).

For a leaf source, two paths go up its own column then across,
or across then up the center. Their disjoint interiors each need
k−1 charged vertices. For each other leaf, switch via the center
in the source row, ascend that leaf and return to the root. At most
two departures outside this leaf contribute, forcing another
max(k−2,0) charges in its column. For a center source, the direct
path and one detour through each leaf have disjoint interiors,
forcing (ℓ+1)(k−1) charges besides the endpoints, which suffices.

For equality start at a bottom leaf. Number rows t from zero at
the bottom. Assign levels min(k,t), min(k,t+1), min(k,t+2) in
the source column, center and other leaves respectively. Adjacent
levels differ by at most one. Charge precisely the vertices with
a higher neighbor and exclude the root from the free set. These
tails number k (including the source), k−1 and max(k−2,0) per
remaining column respectively, giving F(k).

Since q 2^k + F(k) is convex on [2,h], the best certified bound is

    max(2q + N − 2, 4q + N − 4, q 2^h + 2(ℓ−1)).

This generalizes the three-row calculation. The cut reduction and
profile are paper proofs. Run python -B discounted_cut.py to compare
against subset enumeration on rooted digraphs of order four and
connected simple graphs of order five, including infeasible thresholds,
and check profiles through nine rows.

### Fixed-source convexity and skipping thresholds

Fix a nonroot source c at directed distance d from the root. For
1 ≤ k ≤ d let C(k) be the minimum number of charged interior
vertices. Interior here excludes both endpoints. A pricing assigns
a natural level L and binary fee f to each vertex, with L(c)=0,
L(root)=k and L(y) ≤ L(x)+f(x) on each arc. Interior zero fees
give the singleton set. Conversely the capped shortest-path levels
for any feasible singleton set and its complementary fees give a
pricing. On a duplicate-free interior list of length N−2 this makes
the optimum free count N−2−C(k).

Take two pricings and add their levels pointwise to obtain A.
Let B be A plus the sum of their fees. For each of floor and ceiling,
round A/2 and B/2 the same way. Use the first result as the level
and their difference as the fee. The fee is binary since B−A ≤ 2.
Monotonicity of rounding preserves every arc inequality, and the
two output fees sum to the input fees at each vertex. Applying this
to optimizers at k−1 and k+1 gives two feasible pricings at k, so

    2 C(k) ≤ C(k−1) + C(k+1).

In Discounted.lean, Pricing.sound, complete and count give the set
correspondence. Pricing.conserve and convex prove the rounding
argument, and tangent gives the first-difference bound after
shifting the index by one. No symmetry of the graph is needed.

Since C(1)=0, the score at k is at most

    U(k) = q 2^k + N−2 − (k−1) C(2).

The optimizer in discounted_cut.py starts with the exact k=1 score.
For each source with d ≥ 2 it can compute C(2) with one cut.
Scanning downwards, if U(k) is at most the incumbent, the entire
interval [1,k] can be discarded by convexity of U. This argument
uses a separate slope for each source. It makes no convexity
assumption about the minimum cost across sources. Ties can return
a different maximizing board. The worst-case cut count stays at
most that of the full profile since the second cut is reused.

For example, take complete joins between successive layers of sizes
1,5,5,5,1. From the far endpoint C(2)=5 by five internally disjoint
paths and a matching layer separator. At quota one U(4)=16 is below
the initial score 17, eliminating all remaining cuts for that source.
The Python checks compare against subset enumeration at two quotas
and full profiles on three widths at three quotas. The cut algorithm
and pruning loop themselves remain outside the Lean formalization.

### Paths times cones, including directed factors

Let H have n ≥ 2 vertices and a vertex o joined in both directions
to every other vertex. All other arcs are arbitrary. Let δ be the
minimum number of distinct out-neighbors other than oneself among
vertices s ≠ o, counting o as a neighbor. Root P_h □ H at the top
copy of o, with h ≥ 2 rows and N = hn. For 1 ≤ k ≤ h the exact
maximum number of free interior vertices is

    F(k) = N − 1 − k − δ(k−1) − (n−1−δ) max(k−2,0).

Thus only the minimum out-degree matters. The star has δ = 1.
No larger k is feasible since every source reaches the root in at
most h steps even without discounts.

To prove the upper bound on F, count paid departures including
the source, excluding the root. From a source in column s, enter
each column x in the source row, then ascend to the top and, for
x ≠ o, take the final arc to the root. The entry costs at most
zero for s, one for its a distinct out-neighbors, and two for the
remaining n−1−a columns via o. For s = o all other columns are
neighbors. After entry the lists of departures are disjoint, even
when an entry path uses a departure from another list. Only the
suffixes are summed. Each suffix needs at least k minus its entry
allowance in paid departures, floored at zero. This gives the
displayed bound since a ≥ δ and replacing a two-step allowance
by a one-step allowance can only increase the required payment.

For equality choose a bottom source s attaining δ. Give column x
offset b equal to its directed distance from s in H. In row t
counted from zero at the bottom use height t+b, level min(k,t+b)
and fee one exactly when t+b < k. Every arc increases height by
at most one by the triangle inequality. The root has height h,
and exactly max(k−b,0) rows pay in each column. This one source
works at every threshold.

For positive quota q the optimal discounted stack certificate is

    max(2q + N − 2, 4q + N − 3 − δ, q 2^h + 2n − 3 − δ).

Indeed F is affine from 2 through h, so adding the convex exponential
leaves only those two endpoints and k = 1 to check. This optimizes
the certificate family and gives a lower bound on rooted pebbling.

In Discounted.lean, Pricing.coneLower sums arbitrary supplied column
routes and coneDegree handles the minimum degree comparison.
conePricing and coneColumnCost verify feasibility from the height
inequality and the exact payment for a parametrized column. The
product indexing, disjointness, entry paths and endpoint optimization
are paper arguments. Run python -B cone_profile_checks.py for all
64 directed cones of order four and 64 undirected cones of order
five with fixed universal root, each at heights 2, 3 and 5. The
checks compare every threshold with the cut solver, verify witness
distances independently and test the endpoint formula at two quotas.

### One-way access to the root

Keep h,n at least two and require only the arcs x -> o for x distinct
from o. For each source column s let d(x) be distance from s in H,
ignoring unreachable x in sums. Put L = h if s differs from o and
L = h-1 otherwise. For 1 <= k <= L the maximum free count over
sources in that column is exactly

    hn - 1 - C_s(k),    C_s(k) = sum_x max(k - d(x), 0).

Take the maximum over eligible s for the full profile. The ordinary
distance from the bottom to the root is L and no higher row can
improve it. For any source row enter each reachable column along
a shortest horizontal path. Its entry level is at most d(x).
Ascend that column and take the final arc to o if needed. These
suffixes have disjoint departure sets, so their charges sum to at
least C_s(k). Unreachable columns require no lower bound.

For attainment start at the bottom and replace infinite distances
by h, truncating all larger distances there too. Height t+d(x)
in row t from the bottom increases by at most one on every arc.
Charge precisely the vertices below height k. The root is excluded
and the source included. Each column contributes the stated term.
In particular an isolated outgoing neighborhood of o can make the
bottom copy of o attractive even though it loses one threshold.

For fixed s maximize q 2^k - C_s(k) before adding hn-1. The forward
difference is q 2^k minus the size of the outgoing ball of radius k.
At an interior first maximum the previous difference is positive
and the next is nonpositive. Thus the ball must grow at that radius.
It suffices to test 1, L and finite distances strictly between them.
After one BFS per source, sorting and prefix sums evaluate these
candidates in O(n log n) arithmetic operations per source independent
of h, excluding integer bit costs and explicit witness construction.

For example take h=4, q=1 and eleven columns. Let o point only to a,
let a point to all other vertices and let nine leaves point only to o.
A leaf has distance multiplicities 1,1,1,8. Its scores before adding
43 are 1,1,2,-1. Neither o nor a beats 1. Thus threshold three is
essential, yielding 45 within the discounted certificate family.

Discounted.lean proves the variable entry bound (directedLower),
the difference identity (chargeStep) and the interior criterion
(shellPeak). Product routing and attainment use the paper argument
above and the existing conePricing and coneColumnCost lemmas.
Run python -B inward_checks.py to compare every bottom source and
feasible threshold against min-cut on all loopless inward graphs
of order three at heights two and five and order four at height
three, plus a longer directed chain with return arcs and the
eleven-column example.

### Sharp uniform cutoff for full height

Write j = h-1 and m = n-1. For positive integral q, threshold h
is optimal (allowing ties) on every inward graph of this size iff

    q 2^j >= 1 + m j.

Thus the least uniform quota is 1 + floor(m j / 2^j). This is a
statement about the discounted lower bounds. It gives no matching
upper bound for the pebbling number.

Drop the common hn-1 from the objective. Every shorter threshold k
pays at least k for its source, so its score is at most q 2^j - j.
Indeed q 2^k - k has successive differences q 2^k - 1 >= 0.
Every nonroot source at height h pays at most h + m j since each
other finite distance is at least one. Subtracting the shorter
score bound gives exactly q 2^j - 1 - m j as a guaranteed margin.

Both extremes occur in the same graph. Give o no outgoing arcs
and each other vertex arcs to every vertex except itself. Only
nonroot columns can use h, and all pay the dense price. The bottom
copy of o can use j and pays just j. Hence the guaranteed margin
is the exact worst case, even at equality. For example h = 4 and
n = 6 give a tie at quota 2 and a strict loss at quota 1.

Discounted.lean proves uniformEndpoint for abstract distance lists
with the source zero prepended. Omit unreachable columns. The graph
construction above realizes the two lists used for necessity.
In inward_checks.py, optimum uses one BFS per nonroot column and
linear scans without sorting once the uniform quota is met. For a
fixed graph endpoint_quota can certify an earlier transition. If F
is the best free count at h, each shorter candidate with free count
f > F imposes the lower bound ceil((f-F)/(2^h-2^k)) on q. Take the
maximum with one. The shell reduction suffices because any strict
defeat of h has a first maximizing threshold among those candidates.

Run python -B inward_checks.py for the min-cut comparisons above,
quota sweeps through at least one past the uniform cutoff, and
direct enumeration on the sharp family for 2 <= n <= 32 and
2 <= h <= 12.

### Exact loss for every donor profile

For m positive source vertices and internal widths ws, the maximum
sweep loss subject to delivery at most k is exactly m + H_ws(k),
even allowing initial target stock. LayerCapacity.lean proves this in
sweep_bound_iff. For graph applications take all widths positive.
At k = 2q - 1, half_odd gives equality in the donor charge A(q)
for every profile. Improving that charge in a product proof therefore
requires more information than the single donor's delivery bound.

The new direction is attainment. Work backwards from an empty target.
If the width branch wins at budget b, then

    w >= H_tail(2b+1) - H_tail(b) >= b+1.

A row of w ones thus passes exactly b arrivals through and contributes
w to loss. Otherwise use zeros and request 2b+1 arrivals, which emit
exactly b. At the source put 2b+1 on one vertex and one on each other
vertex for the final budget b. This proves sweep_witness, including
ties. Positive target stock cannot improve the result since each unit
reduces the remaining budget by one and H grows at least that fast.

For a fast construction let s_j sum the j smallest widths. Expanding
the recurrence, j zero rows change the source budget to 2^j(k+1)-1.
The remaining rows contribute their widths, so maximize

    m + sum(ws) - s_j + 2^j(k+1) - 1

over j including zero. Every maximizing choice follows winning branches
of the recurrence, since replacing a suboptimal tail would increase
the score. Sort indices to select the zeros and retain physical row
order. For example ws = (13,1,5), m = 2 and k = 2 select the two
narrowest rows. Source (23,1) emits 11, then the rows emit 5, 2, 2
and the total loss is 26.

Run python -B sweep_checks.py to compare the sorted construction
against exhaustive dynamic programming. Every pair count and odd count
in the search can coexist by placing all pairs on one vertex and
choosing odd vertices independently. Incoming flow above 2k+1 already
forces excess delivery even on a zero row. The search also enumerates
target stock and checks the output of each constructed configuration.

### Joint bounds for matching transfers

Let P count pairs sent in a full matching sweep and L count pebbles
lost, including the target pile in both counts. The starting mass is
P + L. Under a local delivery cap k, trade_iff characterizes exactly
which simultaneous lower bounds P >= a and L >= b are possible.
This concerns two alternative uses of the same starting configuration.

Write n for the number of internal rows and s_j for the sum of the
j smallest widths. With m positive source vertices, test j = 0,...,n:

    P_j = 2^j (k+1) - 1
    L_j = P_j + m + sum(ws) - s_j

The answer is yes iff some point meets both bounds. Thus the sharp
loss allowance for a donor required to send at least a pairs is the
largest L_j with P_j >= a. An empty set rules out the donor entirely.

The Lean proof first allows arbitrary choices of zero rows. Its key
estimate (trade_cover) credits each unit of unused delivery budget to
both coordinates simultaneously. For a row with p pairs, o odd piles
and incoming flow b, let y be the row output.

* When b <= o, y = p+b. Keeping the upstream cap k frees k-b units
  of credit, enough for p plus the remaining slack k-y. An all-ones
  row covers the o additional units of loss.
* When b > o, y = p+floor((b+o)/2). Raising the upstream cap to
  2k+1 frees at least p+o+(k-y) units. A zero row suffices.

Target stock consumes at least as much slack as it adds to either
coordinate. Conversely Trade.realize constructs each canonical point
with delivery at most k. For fixed j the source pair count depends
only on j, so zeroing the j narrowest rows maximizes loss. This last
sorting step is the algorithm in trade_checks.py. Scan j downwards
and retain strict records in loss to get the Pareto frontier.
Every retained point delivers exactly k, since positive slack would
give a point strictly better in both coordinates by trade_cover.

For widths (13,1,5), m = 2 and k = 2 the frontier is (23,25) and
(11,26). Requiring 12 sent pairs cuts the loss allowance to 25.
Adding the separate maxima gives 49, while the true mass cap is 48.

Run python -B trade_checks.py for an independent dynamic program
indexed by exact output and exact sent pairs. It enumerates row
parities and target stocks, then replays each retained witness.

### Minimum delivery forced by two sweep thresholds

For positive source size m, suppose a sweep must send at least a
pairs and lose at least b pebbles. How small can the local delivery
be? Write D_j for m plus the sum of the widths remaining after
deleting the j narrowest rows. Then the exact minimum is

    min_{0 <= j <= n} floor(max(a, b - D_j) / 2^j).

Indeed, Trade.reorder commutes adjacent row choices, preserving both
canonical coordinates. It makes no claim about permuting an arbitrary
position. On sorted widths, Trade.compress moves zeros to the front.
If the first row is filled and the suffix has j > 0 zeros, exchange
that row with the last zero of the compressed suffix. The newly filled
row is at least as wide, so loss cannot decrease. prefix_trade gives
the reverse construction, and sorted_trade_iff includes target stock.

For fixed j both demands reduce to max(a, b - D_j) < 2^j (k+1).
Integer division gives the displayed floor directly. In Lean,
delivery_budget_iff tests whether any term is at most k. In Python,
minimum_delivery scans the sorted indices once after sorting, retaining
the first minimizer. Its witness has an empty target, zeros on those
indices, ones elsewhere, and all source piles odd with P_j pairs in
total. A smaller actual delivery would contradict minimality.

For (13,1,5), m = 2 and demands (12,26), the four caps are 12, 6,
3 and 3. Zeroing widths 1 and 5 gives 15 pairs and loss 30 at cap 3.
The check script tests feasible corners and minimal excluded points
against the exact dynamic program, including the sent-axis endpoint.

### Donors sharing a matching-edge budget

Consider two alternative plays on the same stocks. Route locally in
each donor and send pairs from its target across the matching edge,
or sweep all donor piles across their matching edges. Bound the first
play by K total arrivals and ask which lower bounds on total sent
pairs and total loss in the second play can hold simultaneously.
The donors may have different widths and positive source sizes.

For a donor allowed r matching arrivals, the local cap is 2r+1.
At zero count j the canonical sweep point is

    (P, P + D_j),    P = 2^(j+1) - 1 + 2^(j+1) r.

Fix the zero counts in all donors. Choose a donor with largest j.
Giving it all K units and giving every other donor zero increases
each total weakly, since the increment in either coordinate is
bounded above by K times the largest slope. Each new point is
attainable by the single-donor construction. This changes the stocks
and proves a statement about the feasible region across positions.
It does not transfer local deliveries between fixed positions.

Lean proves the two-donor equivalence in pooled_budget_iff, with
donor_iff reducing each term to the sorted scan. For arbitrary finite
pools, pooled_trade_checks.py implements the argument above. Maintain
frontiers Z and F for budgets zero and K. With new donor frontiers
B and A at those budgets, update F by taking the maximal points of
(F+B) union (Z+A), then update Z from Z+B. Here addition takes all
pairwise sums. Pruning is valid since addition preserves dominance.
The number of updates is independent of K, though the frontier sizes
and integer arithmetic costs can vary.

For donors ((1,9),1) and ((13,2),3) at K = 2 the frontier is
(30,34) and (26,43). Both points allocate two arrivals to one donor
with two empty rows. The other donor either empties both rows or
keeps the width-13 row full of ones. Thus requiring 27 sent pairs
reduces the loss cap from 43 to 34.

Run python -B pooled_trade_checks.py to compare against a dynamic
program that tries every budget split, both local output parities,
and every target stock, retaining exact sent counts until the end.

## Finite concentration and the inverse problem

The finite case is now formalized in finite_pool_iff. Pool false
permits arbitrary splits and Pool true requires one side of every
recursive split to receive zero. The empty pool can leave any budget
unused. The stronger pool_ray lemma produces constants a, b, d such
that (a + dr, b + dr) is feasible under the restriction for every
natural r and dominates the requested point at the original budget.
Induction adds intercepts and takes the larger slope. The common
slope within each pair of coordinates is essential to this argument.

For a query (P,L), minimum_budget computes the zero-budget frontier
of all donors except i by combining a prefix and a suffix. For each
point (p,l) there, ask minimum_delivery for the least pre-edge cap C
at donor i meeting (max(0,P-p), max(0,L-l)). Its matching cost is
floor(C/2), since the largest admissible pre-edge value at cost k
is 2k+1. Minimize over points and donor indices. Increasing either
zero-budget contribution can only lower the residual requirements,
so pruning dominated points is safe. Concentration proves that this
search includes an optimum, and each candidate gives a feasible split.

Only the inactive donors may be pruned at budget zero. For example,
with one width-5 row and source size 1, the zero-budget point (1,7)
has higher loss than (3,4). At budget 2 their continuations are
(5,11) and (11,12), reversing the loss order. The inverse scan tests
all row counts for the funded donor. Its work depends on frontier
sizes and integer bit lengths without iterating up to the answer.

## Exact onset of translation

For a fixed pool, let F(k) be the maximal feasible (sent, loss) pairs.
The Lean theorem rays_iff represents its downward closure by a finite
list independent of k. Choosing j empty rows at a donor gives slope
d = 2^(j+1) and intercept (d-1, d-1 + paddingAt). Add intercepts
across donors and take the maximum slope. The upper bound follows by
pricing every budget unit at that maximum. Equality for the chosen
intercepts follows by spending everything on a maximizing donor.
The empty list contributes the constant origin.

Write D for the largest resulting slope. For each slower ray (p,l,d),
its first budget dominated by some slope-D ray is

    min over (q,v,D) of ceil(max(0,p-q,l-v) / (D-d)).

Take K to be the maximum of these costs, or zero for no slower rays.
Each comparison stays true forever once attained. In particular
F(K+r) = F(K) + (Dr,Dr). Lean's pool_translation proves the
corresponding threshold equivalence given the finite bounds and
coverage at K. It uses saturating subtraction in both coordinates.

Lean now proves minimality for any positive jump h. Suppose every
feasible threshold at k remains feasible after adding Dh to both
coordinates at k+h. Apply this to the endpoint of any ray a. If the
witness b at k+h has slope d below D, then at k it beats a by at
least (D-d)h in both coordinates. Repeat from b. The maximum sent
coordinate at k minus the current sent coordinate strictly decreases,
so this process finds a fastest covering ray. This is cover_of_jump.
Together with pool_translation, jump_iff_tail shows that even a single
successful jump implies the full tail equivalence. Thus below K every
positive jump fails for some threshold. The theorem cutoff_iff_jump now computes this least K directly from
the unpruned rays. The pruning algorithm remains outside the proof.

The executable Lean definition peak retains a maximizing witness even
for the empty pool. For each slow a and fastest b, catchUp_le converts
the ceiling of the larger nonnegative deficit divided by the step gap
into the two endpoint inequalities. firstCover minimizes this time
over fastest witnesses, seeded by peak. For an already fastest a,
the zero denominator in Nat division gives zero, justified separately
by self-coverage. cutoffAux takes the maximum over a. Combining
cutoff_iff_jump with jump_iff_tail gives the full tail criterion.
This reference computation uses quadratic comparisons in the raw ray
count, which can itself grow exponentially in the number of donors.

A single threshold can witness failure for every positive jump at
once. At budget k below K, choose the lexicographically greatest
endpoint outside fastest coverage. A fastest witness after a jump
would already cover this point at k. A slower witness would strictly
improve both coordinates at k, and would itself lie outside fastest
coverage by transitivity. This contradicts maximality. The same
argument with ordinary domination puts the chosen point on the
Pareto frontier. Python obstruction finds it by scanning deficits
without evaluating future budgets. The tests check frontier membership
and rejection for jumps of lengths one and three by direct enumeration.
The uniform witness argument is mathematical, not formalized in Lean.

The implementation computes the inner minimum by a monotone scan.
In prune order q decreases and v increases, so p-q increases while
l-v decreases. Only the first index with p-q >= l-v and its predecessor
can be needed, using the sole adjacent endpoint for an exterior crossing.
Clipping the minimum to zero preserves optimality. The crossing tests
q-v <= p-l, and p-l decreases along the slow frontier, so the index
never retreats. For m slow and n fastest points this takes O(m+n)
integer operations and constant extra space per slope comparison.
The test compares all 251 squared ordered pairs of nonempty antichains
on the five-by-five grid against direct minimization.

Run python -B ray_checks.py for the implementation and exhaustive
tests. Within a slope, pruning dominated intercepts after each join
is safe because all future joins add the same intercept and take the
same maximum for both points. Frontier sizes can still grow with the
pool. The algorithm never scans up to K. For one row of width 2N+3
and source size one, the rays start at (1,2N+5) and (3,4) with slopes
2 and 4. Their loss gap forces K = N+1, tested with N = 10^100.

## Frontier membership before stabilization

A ray owns its endpoint at budget k if the endpoint is Pareto maximal
and no faster ray has the same endpoint. Every frontier point has an
owner by finiteness. Equal slopes at the same point give identical
rays. Lean proves the exact membership test in owns_iff and the
no-return property in owns_interval. Thus each distinct ray contributes
on one possibly empty integer interval. With R retained rays there
are at most 2R starts and stops, even for arbitrarily large widths.

For ray (d,p,l) and rival (e,q,v), write x = p-q and y = l-v.
First prune within each slope. For e > d the rival takes over at

    ceil(max(0,x,y) / (e-d)).

Use the earliest such budget as the exclusive stop, or infinity.
For e < d the rival still blocks the ray precisely when

    (d-e) k <= min(-x,-y) - [x = y].

The correction excludes equality in both coordinates. Equivalently,
releaseAt takes the first time the candidate matches or exceeds both
coordinates or strictly exceeds either one. Take the largest release
time over slower rivals and zero as the inclusive start. In the
synthetic example with (d,p,l) equal to (2,6,6), (4,4,4), (6,0,0),
the middle ray owns only budget one. Both changes occur at exact ties.

In ray_checks.py, lifetimes compares whole slope groups by the same
crossing scan as deficits. For slower rivals maximize the corrected
margin above. Before the crossing the uncorrected margin increases
strictly, and after it decreases strictly. At equality subtracting
one cannot put that candidate below either neighbor because all
coordinates are integers. The two crossing candidates still suffice.
With s slopes, the scans therefore cost O(sR) integer operations
and O(R) storage after compilation. The largest finite stop (default
zero) recovers the translation cutoff since fastest coverage fails
exactly when some slower ray owns a frontier point.

The Python tests independently form endpoint sets, retain the fastest
owner at each coincidence and prune by coordinates. On the five-by-five
grid with slopes two and four, budgets zero through three cover every
transition because the relative displacement at three exceeds four.
The scan optimization and owner enumeration are checked in Python.
The Lean interval proof uses the raw ray list.

## Counting failed jumps on the frontier

Fix a budget k and let D be the largest slope. For any positive
integer r, ask which Pareto points remain feasible after adding Dr
to both thresholds and r to the budget. The set of failures is
independent of r, even before stabilization.

In Lean, pool_iff_owner shows that every feasible pair lies below
an owner. The induction in maximal_ray keeps a maximal qualifying
tail endpoint unless the head dominates it strictly or wins a tie.
In either case any tail ray defeating the head would also defeat
the chosen tail endpoint. In particular a Pareto point must equal
an owner endpoint.

For owner a, a successful jump witnessed by b requires b at k to
cover a with at least (D - b.step) r spare in each coordinate.
Maximality rules out positive slack, and the tie rule then forces
a.step = D. Conversely a fastest owner witnesses its own jump.
This is owner_jump. Together with downward closure it yields
cutoff_iff_owners, so the failure count is positive at every budget
strictly below the cutoff and zero thereafter. The classification
requires maximality. A threshold below the frontier can spend
its slack on a short jump.

After within-slope pruning, each distinct failing point corresponds
to exactly one active finite interval. Faster rivals eventually
cover every slower ray, while a fastest ray has no finite stop.
The failure_runs generator sorts the signed interval endpoints
and combines simultaneous changes before emitting constant counts.
This costs O(R log R) time and O(R) space after lifetimes. The
total number of failures across budgets is also the sum of finite
interval lengths, counting a point separately at each budget.
The tests check counts directly against exhaustive allocations at
jump lengths one and three, including budgets beyond the cutoff.

## How long can an interior threshold keep up?

Fix a budget k and demand (p,l). At budget k+r increase both demands
by D r, where D is the peak slope. For a ray (d,x,y) let

    s = min(x + d k - p, y + d k - l).

The translated demand fits this ray exactly when (D-d) r ≤ s.
Discard negative s before taking natural-number differences. A surviving
ray of slope D gives unlimited duration. Otherwise the last feasible
integer r is the maximum of floor(s/(D-d)) over the remaining rays,
with empty maximum -1. In particular one ray witnesses the entire
feasible prefix, even if its endpoint ceases to be Pareto optimal.
Keeping only the owners at k could discard a faster future witness.

Lean's survives_iff proves the ray test and survives_prefix gives
downward closure in r. There is also a test using just one pooled
feasibility query. Put t = max(0, cutoff - k). At k+t every owner
has slope D. If the translated demand fits, take a covering owner
there and cancel D t in both inequalities. That same ray already
covers the original demand and will cover every translation
(survives_forever). Thus any finite nonnegative horizon is below t.

For example, take one donor of source size 1 with width 6N, N ≥ 1.
At k=N the two endpoints are (2N+1,8N+2) and (4N+3,4N+4).
For N ≥ 2 the demand (1,6N+2) misses the fast ray and has slack
2N on the slow ray. Its last successful jump is N, although the
slow frontier point fails immediately.

In horizon_checks.py each slope group is sorted by decreasing sent
and increasing loss. The loss slack is smaller until y-x reaches
l-p, then the sent slack is smaller. Binary search and inspection of
the two neighbors therefore maximize s in O(log(1+m)) time for a
group of m points, with constant auxiliary space. The exhaustive
check compares every demand in a bounding box extended by one on
each axis with direct allocations through and beyond stabilization.

## Independent rates and gaps

Let the two demands at budget k+r be p+ur and l+vr. For one
coordinate write x for the supply at k, d for its slope and s=x-p
for its signed slack. The constraint is (u-d)r ≤ s. When d>u this
gives a lower bound -floor(s/(d-u)), when d<u an upper bound
floor(s/(u-d)), and otherwise it requires s ≥ 0. Intersect both
coordinate intervals with the nonnegative integers on each ray
before taking the union (tracks_iff). Different rays cannot witness
the two coordinates separately.

For N ≥ 0 take one source vertex and a single width N+3. At k=0
the demand (1+r,N+5+3r) always passes the sent test. The loss
options N+5+2r and 4+4r pass exactly at r=0 and r≥N+1 respectively
(tracks_gap). Thus even strictly subpeak rates permit N consecutive
failures between successes. Binary search for the first failure
using only endpoint feasibility can miss this entire gap.

For u,v ≤ D and r ≥ max(cutoff-k,p,l), tracks_tail reduces the
question to one peak ray meeting just the coordinates of rate D
at k. Indeed an owner at k+r must be fastest, and each slower
coordinate has gained at least r units of slack relative to demand.
In particular two strictly slower rates guarantee eventual success.
If either rate exceeds D every ray instead has a finite upper bound.

window_checks.py sorts and merges the integer intervals, including
adjacent ones. For M retained intercepts it takes O(M log(M+1))
arithmetic operations and O(M) space independent of gap length.
For exhaustive tests, one plus the largest absolute initial slack
bounds all changes since nonzero relative speeds are integral.
The test uses a conservative bound from the largest initial supplies
and demands, then checks the infinite tail as well as finite endpoints.

## A reserve split after the budget is fixed

Fix budget k and baseline demands (p,l). CoversReserve asks whether
every split (i,n-i) of n additional units can be met, allowing the
allocation to depend on i. A fixed allocation instead has to meet
(p+n,l+n), by considering both endpoints with the same allocation.

At sent increment i, let Y be the largest loss capacity among rays
with sent capacity at least p+i. The first failing loss increment
is j = max(0,Y-l+1), or zero if there are no such rays. The smallest
failing total is the minimum of i+j. Between successive removals of
rays, j is constant, so only i=0 and i=x-p+1 for sent capacities
x ≥ p matter. Lean proves this reduction in reserve_iff_cuts and
the exclusion of every larger reserve in reserve_lt_failure.

reserve_checks.py scans the Pareto frontier in decreasing sent order.
Just before processing (x,y), the points already processed have sent
capacity strictly above x, and the last processed loss is their
maximum. Thus the scan takes linear time and constant extra space
after frontier construction. It returns a failing split as well as
its total. A zero total means the baseline itself fails.

When the baseline is feasible, let M be the largest fixed reserve
and A the largest adaptive one. Then M ≤ A ≤ 2M+1. The upper bound
follows by testing the midpoint (reserve_midpoint). The odd term
is necessary even for one donor. Take t ≥ 1, h = 2^t, source size
one, t-1 unit widths and one width 2h+1. At budget zero the last
two rays give (h-1,3h+1) and (2h-1,2h). All earlier rays have
sent capacity below h. With baseline (0,h+1), the first point
covers splits of 2h-1 with i < h and the second covers i ≥ h.
Neither can meet increment (h,h), nor can any earlier ray.
Hence M=h-1 and A=2h-1. Lean proves the general two-witness
criterion reserve_sharp. The width construction is derived here
and checked computationally through selected exponents up to 512.

## The minimum number of preselected rays

Fix k, p, l and a feasible reserve n. Suppose we must preselect a
list of budget rays, then choose one entry after learning the split.
The minimum list length equals the maximum number of splits such
that no ray serves two of them. This counts capacity choices at the
given budget. Different rays can use the same budget distribution.

Indeed, a capacity point (x,y) serves exactly the integers in
[0,n] satisfying p+i ≤ x and l+n-i ≤ y. At the first uncovered
integer s, choose a serving ray maximizing x. Record s and resume
at x+1-p. The chosen interval covers everything skipped. Every ray
serving s ends before the next recorded integer, so the recorded
integers are pairwise incompatible. Conversely any covering list
needs a different entry for each such integer. Lean proves both
directions for arbitrary suffixes in reserve_menu and
menu_lower_bound. Taking s = 0 gives the stated equality.

After Pareto pruning, scan by increasing x. At each step consume
all remaining points satisfying the current loss requirement and
take the last one. Earlier consumed points cannot reach the next
split. If no newly consumed point reaches s, that split is infeasible.
This takes linear time in frontier size after evaluation, independent
of the number of splits under unit-cost arithmetic. menu_checks.py
checks both certificates against exhaustive donor totals and tries
every menu one entry smaller on small instances.

There is no uniform bound on menu size even at budget zero. Take
d ≥ 1 identical donors of source size one and single width four.
Each contributes (1,6) or (3,4), giving exactly the frontier
(d+2j,6d-2j) for 0 ≤ j ≤ d. Set (p,l) = (d,4d). For n = 2d-1
the j-th point serves [2j-1,2j] intersected with [0,n]. These
nonempty intervals partition the splits, forcing all d+1 choices.
For n = 2d only even splits are served, so reserve_lt_failure
excludes every larger total too. The family argument here is
informal and the script checks it through d = 64.

## Reserve capacity under a menu size constraint

Fix the budget k and base demands p,l. Write (x,y) for capacities
after subtracting p,l and discard points with a negative coordinate.
Let F(h,s) be the first total n for which h choices cannot cover
the suffix [s,n]. The empty suffix counts as covered. In particular
F(h,0) = 0 means even the base demand fails. Otherwise the largest
reserve is F(h,0)-1. Lean proves the exact threshold for every
suffix in menuLimit_spec.

    F(0,s) = s
    F(h+1,s) = max({s} ∪ {min(s+y+1, F(h,x+1)) : x ≥ s})

For n ≥ s, choose an entry covering s. It covers through min(x,n)
exactly when it reaches s and n < s+y+1. Removing that occurrence
leaves the suffix starting at x+1 covered by at most h entries.
Conversely prefixing this entry to a suffix menu suffices. The +1
in both terms matters because splits are integral.

### Linear time per row after Pareto pruning

Keep m points in increasing x order, indexed from zero. Domination
allows substitution in any menu, so y now strictly decreases.
Only starts S = [0,x₀+1,...,x_(m-1)+1] occur. The previous row P
is nondecreasing along S since shortening a suffix preserves coverage.
For each start s = S[i], include P[i] as a candidate since unused
choices are allowed. This permits scanning even points with x < s,
whose continuation value P[j+1] is at most P[i].

Find the first j with P[j+1] > s+y_j+1, using m if absent. Before
it the minimum equals the increasing continuation value, with best
value P[j] (P[0] is harmless for j = 0). From j onward the minimum
equals the decreasing first term. Thus the scan needs only those two
candidates and P[i]. As s increases the crossing never moves left.
This proves O(m) arithmetic operations per row and O(m) space.
A repeated whole row is a fixed point. Equality at the initial start
alone does not justify stopping. At m choices the full frontier fits.

menu_limit_checks.py compares this scan with the literal recurrence
on exhaustive donor totals, checks both sides of each threshold via
minimum_menu, and tests saturation against first_failure.

### When two choices attain the endpoint bound

Write x,y for capacities after subtracting the base demands p,l.
A pair a,b suffices for reserve n precisely in the following order
(or with the roles exchanged).

    x_a >= 0     y_a >= n     x_b >= n     y_b >= 0
    x_a + y_b + 1 >= n

Indeed a covers the left endpoint and b the right. If a cannot cover
everything, both its first missed split x_a+1 and the final split
must use the other choice. Conversely these conditions cover every
integer split. The same choice can appear twice. Lean proves this
criterion in two_choice_iff and proves saturation for all menu sizes
at least two in bridge_saturation when one coordinate caps n globally.

After stabilization at K, use signed fastest intercepts x,y after
subtracting p,l, so every point translates by t = d*k on both axes.
Let E = min(max x, max y). No menu can exceed E+t by the endpoint
tests. To attain it with two choices, the left entry must have y >= E
and the right entry x >= E. These filters are independent of k.
Maximize x among left entries to obtain u, and y among right entries
to obtain v. Both improvements preserve all remaining inequalities.
Thus the exact condition for attaining a nonnegative cap is

    t >= max(0, -E, -u, -v, E-u-v-1).

For d positive, round up after dividing by d and take the maximum
with K. This takes two linear scans once the stable frontier is known.
The same two intercepts remain optimal forever. For d zero just test
the inequality at zero. The onset concerns the stable regime only.

For eight donors each with one intermediate width 5 and source size 1,
take p=0 and l=28. Stabilization starts at k=2 with d=4. Here E=24,
u=10 and v=4. At k=2 the best two entries leave split 19 uncovered
at reserve 32, while three entries suffice. At k=3 two attain 36.
Run python -B two_choice_checks.py for this example, a 101-digit
budget and comparisons with the menu recurrence and greedy witnesses.

### Arbitrary menu sizes on a translating frontier

Fix a signed target intercept e, usually E minus a chosen slack. Write
(x,y) for a fastest intercept after subtracting the demands. At common
shift t the target is n=e+t. Each point covers the integer interval
[e-y,x+t] intersected with [0,n]. For n nonnegative a menu succeeds
exactly when it contains a chain with

* first y at least e and first x at least -t,
* strictly increasing x, with t >= e-x_i-y_(i+1)-1 at each step,
* final x at least e.

Indeed, select a point covering the first outstanding integer, remove
it and continue just beyond its right endpoint. All later splits
remain covered by the remaining points. Conversely the inequalities
ensure that no integer is skipped. StableMenu.lean proves this reduction
(path_spec) and separates the shift from the maximum edge cost
(cost_spec and onset_iff). These lemmas use arbitrary signed points.
The application to donors assumes the previously established stable
frontier. Replacing dominated entries cannot increase menu size.

Initialize each eligible start with cost max(0,-e,-x). For each extra
choice retain old costs and relax every increasing edge by taking
the maximum of its cost and the predecessor's old cost, minimizing
over predecessors. This works because a lower cost at the same point
can only improve every continuation. Minimize over final points and
round up as in the two-choice case. For r points the first h rows
by direct relaxation take O(h r²) time and O(h r) space including witness reconstruction.
No iteration depends on the magnitude of the budget.

### A family requiring four choices at stabilization

Take m identical width-5 donors with source size 1, p=0 and loss
demand 7m/2, for m a positive multiple of 6. Choosing the higher
step in j donors gives fastest signed points

    x_j = m+2j,   y_j = 7m/2-3j,   1 <= j <= m.

At k=2 the j=1 point dominates the sole slower point (j=0, step 2).
Here e=3m, so the largest initial index is m/6 and the last must be m.
At shift t=8 the largest next index is

    min(m, floor(m/2 + 2j/3 + 3)).

Monotonicity makes this greedy choice optimal. The second index is
at most 11m/18+3 and the third at most 49m/54+5, strictly below m
for m>54. Conversely, dropping the positive rounding allowance gives
successive lower bounds 11m/18, 49m/54 and finally m after clipping.
Thus four choices are necessary and sufficient for every such m>54.
The two-choice threshold grows without bound since reaching m on
the second step requires t >= 7m/6-1.

Run python -B stable_menu_checks.py for comparisons with exhaustive
subsets and the full ray solver. The additional m=64 case checks
rounding outside the divisible family. Its first four onset budgets
are impossible, 19, 3 and 2 respectively.

### Linear time per stable menu row

On a Pareto frontier sorted by increasing x, y decreases. Let u be
the last point with y >= e. If x_u >= e, u alone attains the least
admissible shift max(0,-e,-x_u), since no start has a larger x.
Otherwise let v be the first point with x >= e. Keep only [u,v].

To see why this works, fix a feasible shift. Replace the prefix up
through the last point at or left of u by u. The initial cost can only
fall, and the next edge gets a weakly larger predecessor x. Replace
the first point at or beyond v by v and stop. The entering edge gets
a weakly larger destination y. The same argument applies to every
intermediate endpoint, so at fixed row depth reachable endpoints from
u form a prefix. Thus minimum shifts C_i are nondecreasing there, with
unreachable points treated as infinity. Pebbling.Layer.Stable.clip proves this
chain transformation for arbitrary edge bounds and ordered frontiers.

For destination j put q = e-y_j-1. In addition to retaining C_j,
minimize max(C_i,q-x_i) over finite i < j. Left of the first index
with x_i+C_i >= q the maximum equals q-x_i and decreases. From that
index onward it equals C_i and never decreases. Test just the last
index on the left and the first on the right when present. This is
the bracket condition of crossing_min in StableMenu.lean. As j grows,
q never decreases and new predecessors enter only on the right.
A cursor can therefore skip each predecessor at most once per row.
All comparisons use the old row, including when the cursor meets an
unreachable point. An unchanged row is a fixed point for all later sizes.

After sorting and stabilization, the first h <= r rows now cost O(hr)
time including path reconstruction and O(hr) space with parents, or
O(r) working space for thresholds alone. Run python -B stable_menu_checks.py
for the exhaustive donor checks and 300 seeded synthetic frontiers.
The latter compare every suffix cost against the unrestricted quadratic
recurrence and check the returned chains directly.

### A single size cap without computing all smaller rows

For a large cap h, single_onset in stable_menu_checks.py finds the
first stable budget and a shortest menu there in O(r log²(r+1))
arithmetic and comparison operations and O(r) space after stabilization.
The operation count is independent of coordinate magnitude. The row
algorithm remains useful for small caps and for the whole tradeoff.

At shift t require t ≥ max(0,-e). Starting at split s = 0, take the
rightmost point with y+s ≥ e. If absent or x+t < s, coverage fails.
Otherwise advance to x+t+1, stopping successfully when x ≥ e.
Each choice maximizes the covered prefix, so replacing the first point
of any feasible path leaves a shorter or equal suffix. Induction gives
minimum cardinality. Previously scanned points cannot reach the new s.
One cursor therefore decides feasibility in linear time, even for h > r.

Feasibility is upward closed despite the growing reserve e+t. The
initial condition weakens, each edge condition weakens, and the final
condition x ≥ e is unchanged. At the least feasible integer shift at
least one constraint is tight. Thus search only

    max(0,-e),   -x_i for y_i ≥ e,   e-x_i-y_j-1 for i < j.

StableMenu.lean proves greedy_step, feasible_mono and first_event.
The last uses cost_edge to trace a tight maximum to an actual edge.
These lemmas concern the mathematical decision and candidate set.
The following selection algorithm is justified here.

Each fixed i gives a sorted edge row in j. Keep an index interval per
row and treat the other events as singleton rows. Choose a weighted
median of row midpoint values with weights equal to interval lengths.
On success save the pivot as a possible answer and discard the upper
half including the midpoint in each row whose midpoint is at least
the pivot. On failure discard the lower half including the midpoint
for rows whose midpoint is at most the pivot. Every discarded feasible
value is bounded below by a saved success. At least half the weight
qualifies and each qualifying row loses at least half its entries,
even with ties. Hence O(log(r+1)) rounds suffice, each dominated by
sorting O(r) midpoint records. No edge matrix is allocated.

For positive slope d round the least successful shift up to a multiple
of d and respect the stabilization budget. Rerun greedy there since
rounding can shorten the witness. For zero slope the first stable test
is definitive. The existing test command also compares this search
with the row thresholds and checks shortest witnesses at onset.

## Certifying the minimum stable menu

At fixed shift t, each adjusted point (x,y) covers the integer interval
[e-y,x+t] clipped to [0,e+t]. Assume the domain is nonempty. Either
there is a gap or the minimum menu size equals the maximum number of
splits such that no point covers two of them.

Indeed, mark the first remaining split and select an interval reaching
as far right as possible through it. If none exists the mark is a gap.
Otherwise continue just beyond that interval. No interval through a
mark reaches the next mark, hence none reaches any later mark either.
Every cover therefore needs one distinct point per mark. On completion
the selected intervals attain this bound. Stopping after h choices
with a suffix left gives h+1 marks by adding its first split.

StableMenu.lean proves blocked_iff for arbitrary finite point lists,
including duplicates. Blocked allows skipping ahead within a suffix.
Its zero-cap case uses the suffix start as the final mark. The proof
uses path_spec to restrict a hypothetical cover to each shorter suffix.
For positive caps, feasible_mono makes a failure at the preceding
stable budget and a cover at onset sufficient to certify minimality.
Check the domain separately when e+t is negative.

Run python -B stable_menu_checks.py. The sorted sweep in decide_menu
returns both witnesses in linear time. The independent checker counts
hits per point and checks both endpoints of every claimed cover block.
For e=3 and adjusted points (0,3),(3,1), shift zero leaves split 1
uncovered. Shift one gives blocks [0,1] and [2,4] with marks 0 and 2.
This lower bound concerns the menu strategy alone.

## Unequal prices for reserve choices

At fixed shift t, charge a natural price w(a) once for including point
a in the menu. Keep dominated points if they are cheaper. For example,
with e = 3 and t = 0, (3,3) covers everything for 10, while (0,3)
and (3,2) together cost only 2 + 3. Both are dominated by (3,3).

The Lean theorem Pebbling.Layer.Stable.price_duality (see
StableMenu.lean) certifies any lower bound k. Assign
a natural value v(s) to each remaining suffix, zero past e+t. For
each choice (x,y) covering s require

    v(s) <= w(x,y) + v(x+t+1).

Then every cover costs at least v(0). Delete a choice covering the
first split and recurse beyond its reach. Conversely take v(s) to
be the minimum suffix price capped at k, using k for infeasible
suffixes. Prepending a choice proves the inequality when the next
value is below k. At the cap the inequality holds automatically.
Thus v(0) can equal k exactly when all covers cost at least k.
This also handles empty domains and free choices.

Run python -B weighted_menu_checks.py. The solver caps at one plus
the sum of all prices, so hitting the cap proves a gap. Sweep zero
and the clipped exclusive ends in descending order. After evaluating
each end, insert its intervals with key price plus that end's value.
Discard heap minima whose left endpoints exceed the current split.
They can never become usable again. Each transition thus sees the
cheapest usable continuation in O(m log m) total time and O(m) space
for m points, independent of the split count.

For verification extend each stored value leftwards to just after
the preceding event, with zero beyond the final event. This gives a
nonincreasing function, so checking each interval at its leftmost
split suffices. Only nonnegative starts matter for the solver.
To extend to negative starts in the Lean definition use zero there.
The matching menu proves optimality without trusting heap operations.
Prices measure menu selection only and do not change pebbling costs.

### Fractional stable menus round at no extra cost

Suppose each available point a receives a nonnegative rational
coefficient c(a)/d, with d positive. Require total coefficient at
least one on each split. Expand the numerators into a list xs with
c(a) copies of a. Then StableMenu.lean (round_multicover) gives a
cover using only points of positive coefficient, costing at most

    floor(sum_a c(a) w(a) / d).

Here prices are natural numbers. Rational prices work after scaling
to common units before rounding. List inclusion restricts support,
and repeated selections can be dropped since prices are nonnegative.

The key refinement in monotone_price_duality is that later suffixes
have fewer constraints. Their capped optimum v therefore decreases
weakly. Put load v(i) - v(i+1) on split i. These loads sum to v(0).
For a point covering [L,R] after clipping, its total load telescopes
to v(L) - v(R+1), at most its price by the potential inequality at L.

Lean implements this counting argument in charge_step by tracking
the remaining charge for each copy at s as the smaller of its price
and the truncated difference v(s) - v(x+t+1). This can only decrease.
For a copy covering s it decreases by exactly the split load. Hence
d copies per split force total price at least d times any integral
lower bound. Taking the bound one above the displayed floor rules
out failure of rounding, even for zero prices or an empty domain.

The Python checker stores loads only at events where the value drops.
Prefix sums over those sites check each original interval directly.
For unit prices the positive-load sites in a feasible instance are
pairwise incompatible splits, since no point can carry two units.
Thus fractional selection alone cannot improve the stable menu size.
This conclusion assumes the fixed interval model and says nothing
about jointly paying for pebbling moves shared by different choices.

### Which points can occur in an optimal stable menu?

Let C be the minimum price of a feasible cover. For an available
point a with nonempty clipped interval [L,R], write P(L) for the
minimum cost of covering splits strictly before L and S(R+1) for
the minimum cost strictly after R. The cheapest menu containing a costs

    M(a) = w(a) + min(C, P(L) + S(R+1)).

Thus M(a) - C is the exact extra budget needed to admit a. Equality
M(a) = C tests membership in some optimum, including ties. An empty
interval simply costs w(a) extra.

StableMenu.lean proves the equivalent budget statement mandatory_iff.
Remove one occurrence of a. If coverage survives, the remaining price
is at least C. Otherwise some split s covered by a is now uncovered.
Every remaining interval ends before s or starts after s (empty
intervals can go on either side). Partition by whether the right
endpoint is below s. The two lists cover the prefix and suffix
respectively, with no double charge. Conversely, append a to a full
cover or to the concatenation of the two partial covers.

The C term matters even for nonempty intervals. On three splits take
a free middle singleton and one full interval costing five. Requiring
the singleton costs five in total, while separate side purchases would
charge ten for the same interval.

In weighted_menu_checks.py, mandatory_prices reflects i to e+t-i,
which swaps the coordinates of every point. The reflected suffix
starting at e+t+1-L is exactly the original prefix. Both queries are
stored exclusive endpoints, so two sweeps give all prices in O(n log n)
time and O(n) space for n points, counting arithmetic operations.
The checker compares every entry against direct subset enumeration.

### Surviving loss of one reserve choice

For distinct menu entries, surviving deletion of any one entry and
covering initially is equivalent to covering every split at least
twice. A split of depth one identifies a fatal deletion immediately.
This requirement can cost more than twice the ordinary optimum.
On splits 0 through 2 take a full interval priced 1 and three
singletons priced 3 each. All four are necessary, costing 10.

StableMenu.lean proves backup_iff. Read chosen points by decreasing y,
so left endpoints increase weakly. Initially both exclusive ends l,h
are zero. At split i the remaining demand is [l ≤ i] + [h ≤ i].
If l is still in the domain and the next interval starts after l,
no remaining choice can supply that split. Otherwise an interval
ending just before r removes one unit on [l,r), possibly empty.
The new ends are the largest two of l,h,r in increasing order.
This proves the invariant even with ties and redundant entries.
At termination the smaller end must exceed the last split.

Run python -B backup_checks.py. The optimizer clips to the domain
and processes each available point once. For each larger end h keep
a heap of states keyed by cost. Skipping preserves a state. Before
taking a point discard heap minima with l below its left endpoint,
since all subsequent choices start too late. Only the cheapest
remaining state per h needs a transition. If its l is below r,
taking the point produces ends min(h,r), max(h,r) independently
of l for every improving take. Otherwise skipping that cheapest
state dominates every take in the group, since both ends are at
least as large and prices are nonnegative. Larger ends can only
help under future transitions. Stage all insertions until the
point has been processed to prevent reusing it.

With n points there are at most n+1 distinct larger ends and
O(n²) insertions and removals overall, giving O(n² log(n+1))
time and O(n²) space including reconstruction links. The oracle
enumerates subsets and explicitly deletes each selected point.
This model protects menu availability only. It assumes no change
to the underlying donor capacities when a choice is lost.

## Arbitrary deletion counts

For f deletions require f+1 covers per position. Process intervals by
increasing left endpoint. Retain the f+1 largest exclusive ends, padded
with zeros. At the next left endpoint L discard states with minimum
end below L since the missing copy at L-1 can never be supplied.
Otherwise every earlier position is covered by induction, and beyond L
only the retained ends matter. Acceptance requires all ends equal stop.

Group by the largest f ends. Taking an interval extending beyond the
minimum drops that minimum, so all such takes have identical successor
within a group. If the cheapest valid state already has minimum at
least the new end, skipping there dominates every take by nonnegative
prices and coordinatewise comparison. This proves the heap rule for
arbitrary f, including zero. With n intervals there are at most
binomial(n+f,f) groups. The method is polynomial for fixed f.

## Polynomial time with the deletion count as input

In flow_menu.py send k=f+1 units from zero to stop. Each distinct
interval has a unit forward arc at its own price. Consecutive endpoints
are joined backwards for free with capacity equal to the interval count.
Across every elementary cut the selected interval count minus the
backward flow equals k, exactly the coverage condition. Conversely set
each backward flow to its coverage surplus. Subtracting consecutive
cut equations gives conservation. This works also for fractional menus.

An integral minimum follows by shortest residual augmentations. Starting
from an optimum of value j there is no negative residual cycle. The
difference to any integral competitor of value j+1 decomposes into a
path and cycles, proving the cheapest path optimal. The same argument
with fractional path weights shows no fractional saving. With n choices,
reject k>n on a nonempty domain, then use O(k n^2) arithmetic operations
and O(n) storage independently of coordinate magnitude.

### Independent certificate for a robust optimum

For a nondecreasing endpoint potential D charge each elementary cut
its potential increment. An interval [l,r) collects D(r)-D(l), so
rebate max(0,D(r)-D(l)-price) once per available interval. Any
fractional k-cover with individual weights at most one costs at least
k times the total increment minus all rebates. The verifier checks
this equality and coverage directly.

Use distances just before the final augmentation. Reaching stop
reaches all nodes by backward arcs, whose flow never exceeds n-1
on an optimal partial flow produced here (initially zero and at
most one added per augmentation). Distances respect residual costs
even after reversing the tight path. Each chosen interval therefore
collects at least its price and each unused interval at most its
price. Backward flow forces zero increment, giving equality.

## Four factors with universal targets

For the product of four stars rooted at their centers, of total order
N, the rooted (k+1)-pebbling number is at most N+16k. In particular
the one-pebble value is exactly N. The upper bound holds for arbitrary
factors with universal targets by passing to spanning stars.

Here is the missing even-quota argument for the three-factor donor of
order n. Write C for the sum of rounded-up halves. We construct an
inward delivery U with C <= n+8 floor(U/2). Vertices are indexed by
their noncentral coordinates. Singles form the middle row, pairs are
edges between singles, and each triple can send to its three edges.

Send each triple pair to an odd pile if possible, otherwise arbitrarily.
Let E be the total number sent, x the initial stocks on edges and y the
resulting stocks. Put P=sum floor(y/2). The exact slack in bounding
edge charge plus E by the number of edges plus 2P is

    S = sum floor(x/2) + number of even y.

Indeed y sums to the sum of x plus E. A move leaves at least one of
its three options even. After two or more moves at least two edges are
even. If all three last options were odd, an earlier even edge survives
outside them. Otherwise at least two options finish even. Thus
S >= min(E,2), and S<=1 implies P<=1.

Form components on singles using edges with y>=2. For each component
write s for order, M for middle stock, p for edge pairs and
v=floor((M+p)/2). By the spanning tree routing above it delivers v.
Define its saving as

    B = s + 4v - C(middle component) - 2p.

For s>=2 this is at least s-2+M, using C<=M. For singletons it is
nonnegative and at least three when v>0. Write V=sum v. We need
S+sum B >= 3 whenever V is odd.

If S<=1, a component delivering positively has p<=1. For s>=2 and
M>=2 the bound suffices when S=1. When S=0 we have p=0 and
B >= s+M-2 >= 2, with M=2 giving B>=4 and M>=3 giving B>=3.
The only remaining possibility M=p=1 gives B=s+1. If S>=3 we are done.

Suppose S=2 and all savings vanish. Every nonsingleton then has s=2,
M=0 and odd p. Positive delivery requires some p>=3. Its edge received
an arrival since otherwise floor(x/2)>=3. All alternative edges for
these arrivals are inactive, as each shares an endpoint with this edge.
If any has a singleton, redirect one corresponding arrival there.
The total P cannot drop and S cannot decrease. Otherwise all alternatives
are empty. There are only two even edges available, so every arrival
has the same two alternatives and floor(x/2)=0. Redirect two arrivals
to the same alternative, preserving P and S. In either case the original
edge remains active and the new component has order at least three.
Recompute V and savings. The new S+sum B is at least three.

With root stock t the charge is at most

    n-1 + ceil(t/2) + 4V - 3 [V odd] <= n + 8 floor((t+V)/2).

The first inequality uses the final routing and the triple charge bound
of one per triple plus E. The second follows by parity. This proves the
donor claim with U=t+V. Test the construction with four_stars.py.

Finally pool floor(U/2) from each donor across the fourth star when
their sum exceeds k. Otherwise sweep original pairs to the home fiber.
The loss is at most N-n+8k by the donor claim, leaving at least n+8k
there. Apply the three-star ordinary bound. The lower bound at k=0
is the configuration of singletons everywhere except the target.

## Arbitrarily many universal targets by partial transfers

The four-factor restriction above can be dropped. For a Cartesian
product of d>=1 graphs rooted at universal vertices, write N for its
order and C for the sum of rounded-up halves. For all k>=0,

    mass >= N + k 2^d       suffices for k+1 deliveries,
    C > N + k 2^d           suffices for 2k+2 deliveries.

The one-pebble value is exactly N. This applies at every target for
products of complete graphs. For arbitrary universal-root factors it
only asserts the conclusion at the specified root. If all factors have
order at least two, the slope in mass is sharp by the far-corner stack.

### Preserving both thresholds

Adapt the partial transfer in Chung, Pebbling in Hypercubes (1989),
Theorem 2, case (b3), to many donors. More generally let a rooted
graph have one-pebble mass threshold n and two-pebble sufficient
condition C>n. Adjoin a universal-root factor of order h. Split the
board into a home copy and h-1 donor copies. We prove the two properties
with threshold hn. The singleton starts the induction at n=1.

At mass hn or above, a donor with C>n can send one to the product
root by producing two at its own root. Otherwise sweep every donor
pair home. The loss is exactly the sum of the original donor charges,
at most (h-1)n, so home can finish.

At charge above hn, if home has charge above n it can finish directly.
Otherwise write m and c for home mass and charge. The sum of donor
charges minus (h-1)n exceeds n-c, hence exceeds T=max(0,n-m).
The available donor pairs number at least this excess, since on each
copy the charge exceeds its pair count by at most the copy order.
Here we use n at least the order, automatic for a one-pebble threshold
by the all-singletons obstruction. Transfer exactly T pairs home along
matching edges, from any donors. Home now has mass at least n. Each
transfer decreases donor charge by exactly one. Thus some donor still
has charge above n. Home delivers one and that donor supplies another.

### From inward moves to all quotas

Starting at a singleton, all these moves strictly decrease the number
of noncentral coordinates. Extract the ancestry tree of just one
delivered pebble, pairing its two parents at every noninitial node.
It has height at most d, so its initial stock has mass at most 2^d
and charge at most 2^(d-1). For the charge claim, at height one
the two parents, if present, occupy the same vertex. At greater
height apply subadditivity of rounded halves to the two subtrees.
An initially present root pebble also satisfies the estimate.

Reserve this initial stock, removing it from the working board.
The decrease in charge is at most the charge reserved. Thus one
can reserve k delivery trees under the mass hypothesis, or 2k under
the charge hypothesis, before invoking the respective base threshold.
Disjoint initial stocks allow playback of all schedules in succession.

universal_product.py constructs the base schedules and independently
replays 13966 cases through eight factors. No edge between noncentral
positions of a factor is used.

## Star products at arbitrary targets

Take any rooted graph of order at most n with the two sufficient
thresholds (mass >= n for one, charge > n for two). Appending a
star on h>=3 vertices with target a leaf preserves both properties
with new parameter (h+1)n. Together with the universal case this
gives the product bound for any number of stars at arbitrary targets.
For two trees the ordinary Graham bound is already a theorem of
[Moews](https://www.sciencedirect.com/science/article/pii/009589569290043W).
Here both rooted thresholds propagate, and the initial graph need
not be a tree.

Let A be the target fiber, B the central fiber and the h-2 remaining
copies donors. Set q=max(0,n-mass(A)). A full matching sweep from
donors to B leaves each donor with its original charge as the total
mass loss attributable to that fiber. A partial transfer of t pairs
reduces the sum of donor charges by t. Their available pairs number
at least their total charge minus (h-2)n.

For one delivery assume q>0. Predict the resulting B after the full
sweep. If its charge exceeds n, it supplies two at the center target,
which send one to A. If it has q pairs, send those along the matching
to A instead. If neither holds its predicted mass is at most n+q-1.
The original sum of donor charges must therefore be at least

    (h+1)n - (n-q) - (n+q-1) = (h-1)n+1.

Transfer only enough pairs to bring B to mass n, at most n moves.
Some donor still has charge above n. It supplies two at its own
target, hence one to the center. B independently supplies the other.

For two deliveries write a=C(A), b=C(B). If a>n we are done.
Otherwise q<=n-a. If b>=3n-a, transfer q pairs from B to A.
There are enough since B has at least b-n pairs, and its remaining
charge still exceeds n. Finish with one delivery in A and two in B.

Otherwise put T=3n-a-b>0. The sum of donor charges exceeds (h-2)n+T,
so transfer T pairs to B, retaining a donor of charge above n.
The mass at B is now at least b+T=3n-a, giving at least
(3n-a-n)/2=n-a pairs. Transfer q pairs into A. The remaining mass
at B is at least 3n-a-2q>=n. Thus A and B each supply one, and the
retained donor supplies one more to B. Combining those at B completes
the second delivery to A.

The parameter h+1 for a single leaf-rooted star is exact: place
three on one other leaf and one on each further nontarget leaf,
leaving the center and target empty. There is only one possible
pair move, and the resulting board has no pair. For h=2 use the
universal threshold two. Consequently every product of stars has
ordinary pebbling number at most the product of the individual
pebbling numbers. The inward ancestry argument also gives the
quota increments with d replaced by the sum of target eccentricities.

leaf_product.py tests the leaf case recursively. Every matching
transfer and final delivery is replayed against the original stock.

## Arbitrarily many branches of depth two

The same two thresholds propagate across any tree rooted at
eccentricity two. Give the root cost one, each adjacent leaf cost
one and each branch with a center and k>=1 children cost k+2.
Multiply their sum by the old parameter n. This factor is sharp
for the rooted tree alone. Put three on a selected child in each
deep branch and one on every other child and adjacent leaf.
No first arrival at the root is possible, since before that arrival
each center can receive only one (and cannot send back).

Write A for the root fiber. For one delivery, suppose the deficit
q=n-mass(A) is positive. In each branch fully sweep the children
to the center as in the single-star proof. Let p be the resulting
number of center pairs. If the predicted center charge exceeds n
we can deliver directly. Otherwise the original branch mass is at
most (k+2)n+p unless we can deliver directly too. Indeed the swept
center has mass at most n+p and the difference is the original
child charge. If this exceeds (k+1)n, bring the center just to n
(or leave it if already full), retaining a child of charge above n.
Together these supply a pair at the center target. For adjacent
leaves the analogous inequality is mass<=n+p unless charge>n.
Thus in the remaining case summing gives at least q matching pairs.

For two deliveries suppose a=charge(A)<=n. The sum of positive
branch charge excesses over their costs times n exceeds n-a>=q,
where now q=max(0,n-mass(A)). Every branch can transfer its excess
by matching pairs. Indeed the swept mass is at least the original
branch charge minus kn, and the swept pair count is at least this
mass minus n. For adjacent leaves use k=0 here.

Allocate q transfers within the excesses, leaving one branch with
strict slack. If it transfers t<=n pairs, it can also send one
directly to the root target. For an adjacent leaf its remaining
charge exceeds n. For a deep branch of center charge b, if b>n+t
transfer from the center alone and use its remaining charge.
Otherwise first transfer n+2t-b child pairs to the center.
Child charge exceeds (k+2)n+t-b, hence after this transfer exceeds
kn+n-t>=kn. There are enough pairs since child support is at most
kn. Center mass now reaches n+2t, leaving n after the t transfers.
Use the center and the retained child to send one directly as above.
The filled A independently supplies the other. All moves are inward.

DepthTwo.oneDeliveryBudget applies to pairs of original branch
mass and branch cost in the no-direct-delivery case. The resulting
allocation fits the positive mass excesses, each bounded by the
swept pair count. Equality is allowed throughout this argument.
For two deliveries sweepCapacity instead bounds the positive
charge excess of a deep branch, leaving deepPlan for the branch
identified by reservedAllocation. The graph moves and the fiber
delivery properties remain separate from these arithmetic lemmas.

DepthTwo.Branch.allocation now permits a mixture of adjacent
leaves and deep branches. A leaf of mass m and charge b offers
m-b pairs. The support bound 2b<=m+n covers its positive excess
over n, and strict slack after t transfers gives b-t>n. The
inductive capacity proof combines this with the deep sweep.
The selected index refers to the original mixed list and the
same transfer vector. This proves the arithmetic allocation,
conditional on the fiber data, without asserting graph reachability.

For one delivery Branch.original reconstructs the branch mass
before sweeping as center mass plus incoming pairs plus child
charge. This uses the decomposition of child mass into charge
and pair count. If child charge exceeds threshold+n, taking the
center deficit leaves a strict reserve. Otherwise the swept
support bound controls original mass by cost plus swept pairs.
Branch.oneAllocation sums these alternatives over the mixed tree.
The direct alternative is a numerical sufficient condition,
with realization by graph moves still separate.

For a deep branch, deepReserveIff removes the existential choice
of child transfers. If the center alone cannot reserve a delivery,
use exactly max(0,n+2t-mass) incoming transfers. This number must
fit the incoming capacity and be strictly below child charge minus
threshold. These two conditions also suffice. directIff identifies
the zero-transfer case for both kinds of branches. reserveDeficit
gives minimality from remaining mass alone when n is positive.
These are statements about the specified inward transfer plans.

Branch.slots counts all nonnegative transfer counts admitting a
reserve. The center contribution is min(m-b+1,b-n) with natural
subtraction. The child plan may spend at most the smaller of
incoming pairs and child charge minus threshold minus one.
When child charge exceeds threshold and the resulting mass reaches
n, the number of possible counts is one plus half the spare mass
rounded down. Otherwise it is zero. Both sets are initial segments,
so their union uses the maximum count. slotsIff, directSlots and
jointLimit prove the exact tests, including zero-capacity cases.


## Pairwise exactness of the pooled mixed budget

For a cap pair c = (piles, mass), write

    cost_c(r) = mass*r + piles*mixedFee a b scale r.

Lean now proves that the minimizing rates in 0 <= r <= scale form an
integer interval. The two endpoints are capFirst and capLast. This
uses discrete convexity of mixedFee, convex_endpoint_max and
convex_flat. In particular isMin_iff_bounds identifies the minimizers
with that interval. The auxiliary scan lemmas poolFirst_spec and
poolLast_spec also record that the endpoints are the earliest and
latest minimizers.

pair_exact_iff_common uses mixedBudget_split to show that two caps
attain their pooled budget exactly when they share a minimizing rate.
The new theorem mixedBudget_pairwise_exact_iff extends this to any
finite list: the list attains its pooled budget exactly if and only if
every pair in the list does. The backward implication is the interval
Helly argument. Choose an element maximizing capFirst and one
minimizing capLast. Their pair has a common minimizer r. Bounds place
r between the two selected endpoints, so max(capFirst) <= min(capLast).
Every cap is then minimized at max(capFirst), and
mixedBudget_sum_tight gives equality. Reversing the equality first
uses mixedBudget_partition to obtain a common minimizing rate.

Run python -B depth_two.py to verify the branch inequalities and the
new finite pooling checks. The latter exhaust lists of up to three
caps from twelve small caps on three layer step pairs, checking that
all minimizer sets are intervals and that pairwise exactness agrees
with pooled exactness. Run the DepthTwo Lean checks as described in
the repository build notes.


### Sharp loss from separated minimizer intervals

For a cap pair c let [L_c,U_c] be its minimizing rate interval, where
L_c = capFirst and U_c = capLast. Lean proves that cost_c(r) grows by
at least the distance from this interval:

    r ≤ L_c  =>  budget_c + (L_c-r) ≤ cost_c(r),
    r ≥ U_c  =>  budget_c + (r-U_c) ≤ cost_c(r).

This follows from discrete convexity of capCost. On a convex integer
sequence, every step away from the minimum interval increases the
value by at least one. The relevant lemmas are convex_growth_left
and convex_growth_right, then capCost_growth_left and
capCost_growth_right.

For any two members cL,cU of caps, the new theorem
mixedBudget_loss_ge_pair_gap gives

    sum of separate budgets + (L_cL - U_cU) ≤ pooled budget.

Natural subtraction makes the extra term zero when the two intervals
overlap. At the pooled best rate r0, the three possible positions of
r0 relative to U_cU and L_cL give the gap from one cap alone or from
the sum of the two excesses. The remaining caps only add nonnegative
excess. map_sum_add_excesses_le packages this termwise addition.

Choosing cL with largest capFirst and cU with smallest capLast gives
mixedBudget_loss_ge_endpointGap. The bound is sharp. Take
a=[1,2], b=[2,1], scale=3 and caps [(0,1),(1,0)]. Their costs are
r and 3-r on rates 0 through 3. The minimizer intervals are [0,0]
and [3,3], both separate budgets are zero, and the pooled budget is
three. The pooling loss is three, equal to the endpoint gap.

The same growth argument yields mixedBudget_extreme_pair_exact_iff:
the whole list pools exactly if and only if that single pair of
extreme caps pools exactly. Thus one pair test replaces all pairwise
tests from the preceding theorem. Ties among extreme endpoints are
allowed.

Run python -B depth_two.py. Besides the earlier checks, it verifies
48,420 pair-gap bounds for lists of up to three caps on the three
test layer pairs, checks every tied extreme pair, and confirms the
sharp two-cap example.

### Pooled minimizers lie between component endpoints

The same convex step argument localizes the pooled minimizing rate.
Let cMin be a cap with smallest capFirst and cMax one with largest
capLast. Lean's convex_step_left and convex_step_right show that every
step strictly outside the minimum interval costs at least one unit.
If the pooled first minimizer were below capFirst cMin, then every cap
would decrease by at least one when moving one rate to the right. Summed
over a nonempty list, the pooled cost would decrease, a contradiction.
The right endpoint is symmetric: if capLast of the pool exceeded
capLast cMax, every cap would decrease when moving left.

The theorem pooled_minimizers_between_extremes records

    min_c capFirst(c) <= capFirst(sum c) <= capLast(sum c) <= max_c capLast(c).

It needs a nonempty list supplied by the two extreme witnesses. The
helper capCost_sum rewrites the sum of component cap costs as the cap
cost of their combined caps, and map_sum_succ_le sums the one-unit
increases. The Python check verifies the pooled minimizer interval is
inside the component hull for all lists of up to three caps in the
existing small search.

### Exact pooling when all component intervals overlap

Suppose the largest component first minimizer L is at most the
smallest component last minimizer U. Every component cost is then
minimized throughout [L,U]. At any r in this common interval, summing
component costs and using capCost_sum and mixedBudget_partition
shows that the pooled cost equals the pooled optimum. Thus L and U
are both pooled minimizers. The hull theorem gives the reverse
inequalities, so the pooled minimizer interval is exactly [L,U].

Lean proves this as pooled_minimizers_common_interval. The Python
check also compares the computed pooled endpoints with L and U
whenever all component minimizer intervals overlap.

### Pooled minimizers when component intervals are crossed

Now assume the extreme intervals are crossed: capLast cU <= capFirst cL.
Then every pooled minimizer lies between U = capLast cU and L = capFirst cL:

    capLast cU <= capFirst(pool) <= capLast(pool) <= capFirst cL.

For the lower bound suppose r = capFirst(pool) < U. Every component has
capLast(c) >= U > r, so moving from r to r+1 does not increase any
capCost. The cap cL has r+1 <= L = capFirst cL, so its cost falls by at
least one. The sum therefore strictly falls, contradicting minimality of
the pooled cost at r. The upper bound is symmetric at r = capLast(pool),
using a move from r to r-1 and the cap cU. The helper lemmas
capCost_step_right_le and capCost_step_left_le turn convexity into these
one-step nonincrease facts, and map_sum_lt_of_le_strict sums them.

Together with the overlapping case, this localizes the pooled minimizer
interval on both sides of the extreme intervals. The Python check adds
exact crossed-interval tests for every list of up to three caps in the
small search (5,488 cases, including touching intervals).

### Exact pooling is equivalent to common interval intersection

Combining pairwise exactness with the interval criterion gives a clean
global test. For each cap c let [L_c,U_c] be its minimizer interval.
For two caps, Lean's pair_exact_iff_overlap proves that their combined
cap pools with exact budget if and only if

    L_c <= U_d  and  L_d <= U_c.

The forward direction takes a common minimizer r <= scale and applies
isMin_iff_bounds to both caps. The reverse takes r = max(L_c,L_d),
which lies in both intervals under the two inequalities.

For any finite list of caps, mixedBudget_exact_iff_common_interval now
proves

    sum of separate budgets = pooled budget
      iff  L_c <= U_d for every c,d in the list.

This is the finite intersection condition for intervals on a line.
In particular, if the extreme intervals are crossed, exact pooling is
impossible. Python checks the equivalence on all 5,655 list cases in
the small search. Lean also proves the strict form
mixedBudget_strict_iff_crossed: the pooled budget is strictly larger
than the sum exactly when some cap d has capLast(d) < capFirst(c) for
another cap c in the list.

### Unique pooled minimizer when the extreme intervals touch

Let cMin have the largest first minimizer and cMax the smallest last
minimizer. If these endpoints are equal, the common-interval theorem
applies with a one-point intersection. Hence the pooled minimizer
interval has the same first and last value, so the pooled budget has
a unique minimizer.

Lean proves the fuller statement pooled_minimizers_touch_singleton:
the pooled first and last minimizers both equal the touching point,
and for every feasible rate r the predicate IsBudgetMin holds exactly
when r equals that point. The Python check verifies all touching cases
in the small exhaustive search.
