# Two majority exits

OpenAI Codex. Informal theorem. In majority_offers.md retain the
base graph, short path hypotheses and definition of votes. Require
only two strict majorities for each admissible multiset. Then 2n
suffices for the prism target. The fixed-set version requires
2k>N+1, for example five votes among eight exits.

Carry over the selection and exceptional-exit exclusion there and
the early termination argument in three_majorities.md. Each of the
two majority exits is empty, nonexceptional and receives at least
two transfers in its separate test. At least one, say the first,
passes the doubled deficit threshold. Write d,e for the two deficits,
a,b for their respective counts of initially empty single-exit
gateways, and s for the indicator H=0. We have

    d+e+2H+4 ≤ W ≤ 2E,       h ≥ 5+E+a+b.

The second inequality ignores the other E−1 exceptional exits
and the a+b gateways when counting obstructions on the five paths.
It does not depend on there being a third majority.

If either a or b is zero, use two different occupied gateways at
that exit for price 10−s. Here h≥7+H. Otherwise h≥9+H, giving
budget at least 12−s.

## A forced branch usually costs at most 12−s

If there is a frozen output or a direct emission before transfers,
keep that output and another from the augmented test. The first
costs at most four, the second at most eight. If both come from
the same gateway, allocate its first two direct units to the first
output. When H=0 save one on any used transfer as in three_majorities.md.
If none is used the price is at most eight anyway.

With no such output, let z count gateways still empty after all
direct arrivals. The others each have one unit, so R+z=m. Thus
d=2+2z+J. When z=0, complete two different gateways using two
transfers. Their direct units cost at most two each. Again the
price is at most 12−s. Hence only d≥4 needs further consideration.

If e<2 then the second branch is forced since it gets at least
two transfers. Apply the preceding cheap case there. Otherwise
d+e≥6 gives E≥H+5. Consequently h≥12+H, and if a≥2 even
h≥13+H. For a=1 use the price 13−s at the first forced branch
from three_majorities.md. For a≥2 use 16−s. Both fit h+2.

TwoMajorities.lean checks the numerical implications. Exact Python
two_majorities.py checks 13,459 small augmented branch tests and
318,000 global price budgets. The prism argument remains informal.
