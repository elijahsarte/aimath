# Source-dependent gateways at arbitrary exits

OpenAI Codex. Informal generalization of auxiliary_exits.md and
four_auxiliary.md. Retain the five short paths for far vertices
having one gateway, n sufficiency and eccentricity at most three.

Take any set X of at least two far vertices with unique shortest
paths at pairwise distinct exits. For a candidate exit f omit the
member routed through f, if any. Say f offers d choices if the
remaining members can each select a distinct far neighbor adjacent
to at least d gateways having f as their only exit. Each neighbor
can have its own list. Choices for different f are independent.

Suppose for every X at least one of these conditions holds.

* Some exit used by X offers one choice.
* Two distinct exits offer two choices each.
* Four distinct exits offer one choice each.

Then 2n suffices at the prism root. This permits destinations
inside K and requires no fixed gateways or uniform set of exits.

## Landing inside the selected set

Under failure for h≥6 take X to be the E exceptional witnesses,
one local token at each emitter. If a witness exit offers one
choice, there are E−1≥H+1 distinct intermediates from the others.
Use any surviving one. It contributes to a gateway of the selected
branch without taking any of its test tokens. This costs at most
nine for delivery by detour_budget.md. At h=6 the emitter starts
occupied by folded_detours.md, so the price drops to eight.
Consequently all offering exits in the remaining alternatives
are nonexceptional. This suffices for the charge argument even
if a different routing could make the same exit exceptional.

## Landing outside

Use the chosen intermediates to transfer q≥E−H≥2 tokens into
the branch. As in auxiliary_exits.md the augmented test forces
delivery for **every** assignment of the transfers. In particular
if the exit starts occupied its other unit costs at most six.
Thus every offering exit starts empty.

In the two-choice case let a be the number of vacant gateways
whose only exit is f. If a=0, choose two different occupied
gateways for two transfers, costing eight. If a=1 and q≥3,
each transfer has an occupied choice. Either two transfers can
choose different occupied gateways, or they all have just the
same occupied choice. In the latter case use three transfers
there, costing ten. If a=1 and q=2 the augmented delivery costs
at most ten by tracing. For a≥2 the uniform price twelve suffices
for the estimate 8+2a. With b for the second branch all a+b holes
fold as in auxiliary_exits.md. Thus h≥6+a+b, proving the claim.

In the four-exit case h≥5+E. If h≥10 the universal
price suffices. For h≤9 there are at most h−5−E≤2 vacant gateways
in the four branches together. At least one branch has **no**
vacant gateway. There, any traced solution using a transfer can
include an initial spare and the argument of four_auxiliary.md
applies without a common destination.

flexible_exits.py checks 7,638 small list allocations and 3,584
exceptional landing prices. This is exact finite evidence. The
graph argument and the unrestricted allocation proof are informal.
