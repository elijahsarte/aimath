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
