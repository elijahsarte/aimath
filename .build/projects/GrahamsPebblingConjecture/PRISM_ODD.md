# Reducing the nine-vertex prism test

This is the proof accompanying prism_nine.py. Use an order-nine
representative, a base root r, and the previously verified base and
prism bounds 9 and 18. Write A for the target layer and D for the
other layer. For E equal to the sum of ceiling halves and B the sum
of floor halves, |A|=E(A)+B(A).

To force two at (r,0) whenever E(A)+E(D)>18, take a minimal odd
core of ceiling sum 19. All positive coordinates are odd, and mass
is at least 20. A pebble already on the target can be reserved and
the remaining prism solves once. Thus A_r=0 in a failure.

The checker computes every minimal base odd core of ceiling sum 10
failing to produce two internally. Each such core has B=4 and mass
14. The tests check that adding one arbitrary base pebble enables
two internally. Therefore a base stock of ceiling sum at least 10
failing to deliver two must equal a listed core. For every core the
checker also computes the singleton positions in the opposite layer
which fail to enable one delivery there. Two opposite-layer pebbles
always suffice. These are exact finite checks.

If E(A)>9, then A must be such a core. So E(D)=9, and any pair in
D gives the extra base pebble in A. Otherwise D consists entirely
of ones. Transfer a pair from A into D. Move the resulting pair
along a simple base path to r using the resident pebbles and send
one back to A at r. At least 12 original A pebbles remain, enough
for a second delivery.

Now let E(A)=9−m, E(D)=10+m. Because B(D)≥E(D)−9,
one can withdraw any m pairs Q and send them to A. For every such
withdrawal, A+Q has 9+B(A) pebbles. Reserve any B(A) of these.
The unreserved nine supply one delivery. Hence the residual donor
must fail with those reserved pebbles. This step is the theorem
prism_residual. In particular every residual is a listed core, so
the original donor has 4+m pairs and the same six odd sites as its
residuals. Every original pair can be kept among the final four.

Group the listed cores by parity. Enumerate all distributions of
4+m pairs over the union of their pair sites, requiring every
contained four-pair distribution to be listed in that group.
If B(A)≥2 the activation test solves. If B(A)=1 all positions
of A+Q must belong to the corresponding failing singleton set for
every extraction Q. The function residuals therefore intersects
the failing sets, ruling out the one-pair case if any extracted
position succeeds. Enumerate A as 9−m singletons or one triple
and 7−m singletons, subject to these constraints.

Finally send all donor pairs and test for two in A. If that fails,
try transfers leaving five donor pairs. The six odd sites ensure
residual ceiling sum eleven, so the donor alone can still supply
one opposite delivery. It suffices that the augmented A deliver
one internally. For every case still left, generate an explicit
two-delivery plan with the mixed-radix source-cost calculation on
the 18-vertex graph. Python replays all moves from the original
two layers. The optimizer need not be complete for this last step.
