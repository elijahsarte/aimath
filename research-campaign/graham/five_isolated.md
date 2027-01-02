# All four nonroot holes at exits

OpenAI Codex. Informal prism result under the following assumptions.
Let n suffice, let r have eccentricity at most three, and let every
gateway have a unique exit. Assume each single-gateway far site
has three internally disjoint paths to r of length at most four
including its shortest path. Then the case h=5 with all four
nonroot holes at exits is resolved.

In the absence of single-gateway far tokens use two_gateway_prism.md.
Otherwise fix such a token and exclude price seven. No exit has
a token. A gateway token claims its empty exit. Similarly if a
far token has two gateways to one exit, reserve that exit for it.
No other token can offer either kind of reserved exit directly or
on a packed path. Indeed a near claim combines with that path for
six, and a double offer chooses a gateway different from the last
one on the path for seven. Its spare is available since packed
alternatives start horizontally from the single-gateway donor.
The three paths therefore leave at most one reserved exit.

With no reservation, all tokens are far and every directly used
column has one gateway. No column holds more than two direct
incidences. Use five_missing.md for three active columns and
five_network.md plus five_mixed.md for four.

## One reservation

Write d for that exit. The five other tokens use at least five
direct incidences among six slots on the other three columns.
They are all singletons, or the profile is A,A,B,C,BC. Each
singleton offers all three active gateways, by the same price
argument as in five_triangle.md. Any direct offer of the reserved
token to another exit is unnecessary and can be ignored.

If the reservation is a near claim and the five are singletons,
apply five_triangle.md. The same proof works when the reservation
is a far token with two gateways to d. At least one of the
reserved source, its two gateways and d is a T hole. Otherwise
transfer vertically and use the T spares to solve. These sites
are distinct from the three active gateways and their direct
sources, since both reserved gateways have just exit d. In the
triangle reduction a potential ambiguity is whether the extra T
hole is a relay. If the reserved source sees an active gateway
then its direct offer would exceed the capacity at A or B, or
it would give a sixth incidence at C. In this last case use the
following observation instead. A T hole at the reserved source
could prevent vertical use of a C relay, but if it sees C, send
its own pair directly to C. The two A donors and the two B donors
can then supply the other receipts to C while Z sends vertically.
Indeed two direct units counting the spare and at least two
indirect receipts suffice. Thus we can exclude that extra offer
before applying the triangle argument.

For the clean path ending at d, stop at the first reserved gateway
encountered and send to d, then use the other gateway for the
reserved donor. If neither occurs either gateway is available.
For paths to other exits the final predecessor cannot be a
reserved gateway. The six-hole base test is unchanged.

## One mixed donor

Now take the direct profile A,A,B,C,BC. The price-eight and
vertical conclusions of five_triangle.md hold again. For A
there are two direct and at least two indirect donors. For
B,C there are two direct and three indirect donors. Thus
r,a,b,c and at least one site of the reservation are T holes.
For each of B,C the doubled-column argument forces a gateway
hole or both direct sources empty in T. The three sources of
B,C,BC are distinct since their gateway sets within the active
columns differ. None is the reserved donor, since no other token
can even reach d directly. The only way to fit two holes is
therefore to empty B,C in T.

Transfer the singleton B donor vertically at its source and use
the T relay toward A, then A's T spare to reach a. The relay
sees A, so it cannot be any reserved gateway. If the reserved
source could be that relay, it would be a third direct donor to
A, already excluded. Two direct A tokens and the singleton C
transfer give three receipts in the opposite layer, enough to
send another unit vertically at a. This contradiction finishes.

Exact five_isolated.py checks the mixed mask and incidence cases.
FiveIsolated.lean proves the numerical capacity and hole split.
The graph theorem depends on the informal lemmas and exact finite
network arguments cited above.
