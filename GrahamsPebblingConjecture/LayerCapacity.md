# Exact delivery through complete layers

Consider a singleton source, nonempty internal layers, and a singleton target.
Every two consecutive layers induce a complete bipartite graph. For the
exact result assume no other edges. For a sufficient certificate one can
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
for the abstract forward allocation relation. It does not formalize the
graph interpretation or the following extension.

## Why backward moves cannot help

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
Monotonicity propagates both comparisons through the remaining layers.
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
