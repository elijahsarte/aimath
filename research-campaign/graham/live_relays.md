# Delete all donors touching empty intermediates

OpenAI Codex. Informal prism theorem. Retain n sufficiency, root
eccentricity at most three, and the five short paths for far
vertices with a single gateway. For a far source x with unique
shortest route through g,e, list the single-exit gateways reached
by moving first to a far neighbor and then to a gateway. Exclude
g. Call the source flexible if its list contains a gateway of e
or two distinct gateways of the same other exit. The two
intermediates may be different.

Either condition suffices for the prism bound above r.

1. Any two nonflexible sources of different own exits are at far
   layer distance at most two.
2. There is a fixed exit f such that each nonflexible source has
   at least one listed gateway at f.

This generalizes relay_pairs.md and allows an alternative involving
only a single gateway choice at a common exit.

## Delete before routing

Take the selected tokens of majority_offers.md. By relay_pairs.md
two sources of different exceptional exits cannot be adjacent or
have a common occupied far neighbor. Further, **no vacant far site
can be adjacent to three selected tokens**. Indeed at most two
have any one own exit, so among three choose a pair of different
exits. The third token supplies the second donor in relay_pairs.md.
This applies even to two coincident sources. These cost estimates
use the five short paths, including the ignored empty emitter.

Discard every selected token touching any vacant far neighbor.
At least W−2H=T+4 remain. For each exceptional exit represented
among them choose a single surviving token, preferring a flexible
one. The chosen sources now have distance greater than two in
the far layer. In particular every listed route has a spare at
its intermediate. Choices from distinct sources can be made
independently: their intermediates cannot coincide, and cannot
be other chosen sources. Relay spares remain available even when
other initial pairs at those sites are sent in the direct test.

A route to an exceptional branch immediately solves. At its own
exit redirect the chosen token to a nonemitter as in return_relay.md.
At a different exceptional exit augment the existing test by one
transfer. Both cost at most nine and h≥7. Thus assume no such routes.

## Counting and redirection

Under condition 1 at most one chosen source is nonflexible.
Discard it. The others number Q with 2Q≥T+2. Under condition 2
keep all, so 2Q≥T+4. Assign each flexible source to a branch
where it has two choices, and each retained nonflexible one to f.
If q is the count at a branch and d its doubled deficit, then
some branch satisfies 2q>d, with the stronger 2q>d+2 required
at f under condition 2. Indeed the sum of the right sides is
at most T or T+2 respectively.

At an empty exit the branch delivers by local_offers.md. At
equality of its capacity we can change the gateway of one transfer
even when it uses a different intermediate, since no other chosen
source depends on either route. At f with the stronger inequality
there is no equality case. At an occupied exit two transfers
suffice if sent to the same gateway, but they may be separated.
More generally, R+q+b≥m+3 in the stronger case so delivery is
forced. In the flexible case equality R+q=m+2 under failure
would require an emitter, impossible at an occupied exit.

## Uniform price bound

Every such delivery is affordable. Direct units at gateways
cost at most two and all transfers cost three. Write a for
the number of initially vacant gateways of this branch. Then

    h≥5+E+a,     2E≥2H+4+d

by folding and the total deficit. An occupied exit costs at most
seven. A frozen or direct emission gives price at most ten, since
the second output needs only two units. For a=0 the direct
emission costs at most three, unless frozen. In that frozen case
use a transfer to any gateway with its initial spare, costing
four more, for a total of eight. Thus nine suffices at a=0.

Without a prior emission, d≥2+2z for z gateways still empty after
receipts. At a=0 use either distinct gateways or three transfers
at one, costing at most ten. Otherwise, if z=0 keep at least one
direct unit in the four used, giving price at most eleven. When
z>0 use the full price twelve. The two displayed inequalities
pay each price. This proves the criterion.

LiveRelays.lean checks the arithmetic. Exact live_relays.py
exhausts 147,456 small receipt and transfer assignments, including
the redirection at tight capacity. Neither verifies the whole
graph proof.
