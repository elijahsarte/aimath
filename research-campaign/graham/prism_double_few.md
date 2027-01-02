# One or two direct offers at the vacant two-exit gateway

OpenAI Codex. Informal lemma in the setting of prism_double_mix.md.
With four holes r,a,b,Z, a vacant gateway Z to exactly the
two empty exits a,b and a far token P at x offering only Z,
one or two direct offers to Z suffice. Together with the
previous cases this removes the packing assumption at x
for this arrangement of holes.

## The remaining offers

Write d=1 or 2 for the number of direct offers. The other
5−d tokens cannot solve at price at most six. As in
prism_double_mix.md retain for each far token one flexible
gateway to both exits or two ordinary gateways. An outside
token at an occupied gateway can also make a direct claim
on one exit. With d=2 that claim already combines with two
Z inputs for six, so retain claims only at d=1.

Two rows cannot offer the same exit via distinct gateways.
This would give price six. A near claim in place of a gateway
is even cheaper and uses no transit spare. Consequently
the remaining rows either all use a single flexible gateway
G or all offer the same two gateways G,H, one to each exit.
Indeed a flexible row forces the first case. An ordinary row
with both offers to one exit forces every other row to use
only the opposite exit. There are at least two such rows,
and at most one can be a near claim there, so they match.
Thus any ordinary row must be split, forcing all other
ordinary rows to coincide and excluding a near claim.
Two or more rows consisting solely of near claims on the
same exit would already match.

Three outside tokens via one occupied gateway cost seven
and put a pair on either chosen exit. Hence T is binary with
six holes including r,a,b. At least one of x,Z is a T hole
since otherwise P goes vertically and on via Z in T to an
exit, matched by the three outside tokens in D.

## First bypass

Take the width_five.md path from x marking Z and all nonroot
T holes except x. There are at most five marks. Stop at the
first exit. If it is a or b the first neighbor is far, since
Z cannot occur and is x's only gateway. Transfer there with
its spare and follow the T suffix to this exit. Three outside
tokens still match in D since no ordinary gateway spare was
used. At any occupied D exit reached without Z, transfer
there if it has a T spare.

If this occupied exit is a T hole, Z is absent. For d=1
follow the D path to deliver once. Four outside tokens can
deliver via G even without its spare. For d=2 if the path
avoids G,H there are three outside tokens with their gateway
spares intact. If the path uses one of the retained gateways,
restart the suffix at the last such gateway with an outside
token. The two remaining outside tokens still give one
arrival therefrom even without its spare. Two inputs to Z
match that arrival, providing a second delivery.

The last possibility is a path using Z before its first
exit. That exit u and the entire suffix after Z have spares
in both layers, since Z is the sole mark. For d=2 two direct
inputs to Z suffice to follow the D suffix and transfer at u.
For d=1 retain this suffix for the next step.

## Second bypass when d=1

Choose any outside token at y. For each retained gateway
G or H at least one of y and that gateway is a T hole.
Otherwise go vertically at y and follow in T to an exit
via that gateway, matched in D by the other three outside
tokens. Mark the following vertices on a bypass from y.

* Both exits a,b and all retained outside gateways.
* All other nonroot T holes except x,Z,y.

If every retained gateway is a T hole there are at most
five marks. If one has a spare, y is a T hole and at least
one of x,Z is another. Hence besides r,a,b,x,Z,y at most
one T hole remains, allowing at most five marks again.
The sites x and y are distinct since y does not see Z.

If the path reaches Z before its first exit use the D prefix
from y and the retained suffix from Z to u. If the prefix
meets the suffix after Z, shortcut at the first such contact,
using just the token at y. Otherwise combine the input from
y with P at Z. In both cases transfer at u, which has a T
spare. Transit sites before Z or the shortcut are occupied
in D, and passing x only uses a spare separate from P.

If the path avoids Z and reaches a or b, transfer at its
predecessor and follow in T to the exit. This predecessor is
a gateway and cannot be x or y. It is unmarked, hence has a
T spare. The other three outside tokens match via the retained
gateway for this exit, whose spare is untouched. Finally at
any other first exit follow the D path and transfer there
if possible. If this exit is a T hole it was marked, so no
retained gateway occurred earlier. Deliver once along the
path and use the three outside tokens with their gateway
spare for the other delivery.

Run python3 -B prism_double_few.py. The exact prefix enumeration
rejects 196 and 92 prefixes respectively, leaving one flexible
and one split list at each value of d. It also checks six
marking budgets. The graph and bypass proof is informal.
