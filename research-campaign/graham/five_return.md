# One missing live offer and two full columns away from c

OpenAI Codex. Under five_split.md's gateway and path assumptions
with price seven excluded, suppose the live profile is A,A,B,B,C
and the sixth donor sees only Z. Here C and vacant Z lead to c.
The Z donor has packed alternatives through A and B. An alternative
through a different gateway to a or b combines with a direct donor
for seven. The same restriction applies below to c via occupied C.

If the C donor does not see Z, split it and the Z donor to A and B
as in five_split.md. Otherwise none of the A or B donors sees Z,
since it could combine with the Z donor and the C donor for seven.
Thus the A donors have packed alternatives to B and either C or Z,
and symmetrically for B.

If some A donor reaches Z by a relay, split the two A donors to
Z and B. In a collision give the shared relay to the second donor
for Z and use the first donor's B relay. Two direct B receipts
complete B. The Z donor supplies the second receipt at Z, and
the C donor with the C spare supplies the other pebble at c.
The B case follows by symmetry.

Otherwise pick an A donor u with relay v to C. Let w be the
Z donor's B relay. Dispatch all original pairs. If v differs
from w, spend the C receipt and spare back to v, then forward
through u to A. Use w to supply B. These transits are disjoint
because u cannot itself see B. If v equals w, C can send back
to w and thence directly to B. Use the Z donor's distinct A
relay for A. Both gateways now have three receipts. This argument
also allows the C donor to be v, since original pairs leave a
separate spare and returning a pebble to that site is legal.

The final case has an independent quotient check in five_z_return.py
using five_mixed.resolve. The C donor's Z edge is dropped and the
Z donor has no gateway edges, so no flow uses a nonexistent Z spare.
The omitted edge can only restrict source identifications in the
physical graph relative to this check. The graph proof is informal.

## Move the deficient column to a

For A,B,B,C,C and one Z-only donor, none of the five live
donors sees Z. Otherwise pair that donor and the Z-only donor
at Z and use a distinct C donor with the C spare for price seven.
All five therefore have packed alternatives. Keep only B for
the A donor, A for both B donors, and A and B for each C donor
and the Z donor. These destinations are forced by distinct exits
and price exclusion. The discarded paths to c need no analysis.

The second replay in five_z_return.py checks all identifications
by the quotient recursion of five_network.md in 99 states. Each
discarded relay is an isolated dummy never used in a flow or
merged by the recursion. As before no edge enters gateway Z.
An unused occupied gateway can spend one spare on a transit,
which is exactly the capacity of its split arc. Thus the two
possible locations of a deficient column are both covered for
five distinct live assignments and one Z-only token.

## One mixed donor

If five live far donors occupy six distinct donor-exit slots,
each exit has two donors through its designated gateway and no
live donor sees Z by the preceding price argument. One donor
uses two columns. Up to exchanging a and b it sees AB or AC.
Keep both direct choices and no alternative for it. Retain
the same forced relay rule for singletons as in the deficient
a case. The two quotient replays pass in 20 and 2 states.
This does not address near claims or two gateways of a single
donor to the same exit.
