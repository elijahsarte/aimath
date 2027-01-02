# Two auxiliary exits for prism delivery

OpenAI Codex. Informal theorem. Keep the five short paths,
eccentricity and n sufficiency assumptions of detour_capacity.md.
Replace the transfer assumption by the following. There are two
distinct exits outside the K exits of gateway_capacity.md. For
each such auxiliary exit f fix two distinct gateways having only
exit f. For every set of far vertices with unique shortest paths
at distinct exits there are distinct far neighbors, one per selected
vertex, each adjacent to both fixed gateways of f. Use separate
assignments for the two auxiliary exits.

Then 2n suffices at the prism target. In particular the detours need
not lead back to a congested exit.

## Accounting for a new destination

As in detour_capacity.md it suffices to consider h≥6 with no
inward delivery. Write E for the exceptional branch count and
H for the number of far vacancies. Choose a local token at each
exceptional emitter. For a fixed auxiliary f, route each of these
via its assigned neighbor whenever occupied. This gives q≥E−H≥2
transfers costing three each, independently assignable to either
fixed gateway. These tokens were absent from the test for f by
locality. All outgoing pairs remain usable at intermediate sites
since only their spares are needed there. First do any required
direct sends including the moves of the selected tokens to their
intermediates, then forward at the intermediates.

Write m,R as in detour_capacity.md for f before the transfers.
Retain its actual charge R (an upper bound even after the shared
discount) in the global sum. If f is unblocked this gives
R+E≥m+1+H+2, since f is not exceptional. If blocked the inequality
loses one, as its baseline is m after offsetting frozen outputs.
Consequently R+q≥m+3 or, when blocked, R+q≥m+2. The same branch
capacity argument applied after the transfers would bound R+q
by m+2 or m respectively in failure. Hence the augmented routing
delivers at f, allowing the frozen output when applicable.

## Paying for the delivery

If f starts occupied, send two transfers to one fixed gateway and
use the exit spare for cost seven. Thus both auxiliary exits start
empty under failure. Let a count the empty fixed gateways of f.
There is a delivery costing at most 8+2a.

* For q≥2+a complete both fixed pairs using the 2−a initial
  spares and 2+a transfers. This costs exactly 8+2a.
* Otherwise, if q≤2a, trace the augmented solution. Each of four
  gateway units costs at most two except for at most q transfers
  costing three. This includes any frozen output via its two units.
* These cases exhaust a=0,1,2 since q≥2.

Let b be the analogous count for the other exit. Every empty fixed
gateway appears on a short path from a selected source only with
its own exit, by the same distance argument as folded_detours.md.
Thus each of five disjoint paths, if blocked, must use a vacancy
outside those a+b gateways and the root. Hence h≥6+a+b. The cheaper
of 8+2a and 8+2b is at most h+2, as required.

AuxiliaryExits.lean checks the arithmetic. auxiliary_exits.py
enumerates local branch states with two to five gateways and
verifies actual packet costs, including frozen outputs. Neither
certifies the entire graph argument.
