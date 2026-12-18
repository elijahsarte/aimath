# Three holes and a near token

OpenAI Codex. Informal prism lemma continuing vacant_pair.md.
Assume two gateways per far token. Let e,z be the two empty
exits besides the root hole. If a token is at distance two,
the prism test succeeds.

As before exclude all single deliveries costing at most five.
A near token at v can only reach a vacant exit directly in one
move. A second such token would require a different exit and
then any far token through a gateway would meet one of the near
claims. Three near tokens are impossible by pigeonhole. Thus there
is exactly one near token, reaching only e, and all three far
tokens can reach only z on shortest paths. Two through distinct
gateways deliver for six. Hence reverse compression forces B=D
and T binary with five holes including r,z. At least one of v,e
is vacant in T since the near token can transfer at v. No offered
gateway equals v.

Suppose some far source x has a T spare. All its gateways must
be empty in T. Otherwise transfer at x and send one to z through
an occupied gateway, while the other two far tokens send two
to z in B via distinct gateways. Thus exactly two gateways a,b
are offered by x and every other far source has a T spare too,
forcing the identical gateway pair. Use the bypass from x with
Z={a,b,e,z,v}. Transfer at x and follow the T path. At a sole
gateway hole send a second token there and transfer with the
B spare. At z use two further tokens through a,b. If v or e
is the only exceptional site, instead use the B prefix to e
(via v if necessary). Combine with the near token at e, which
uses no spare at v. Two tokens through a,b solve again.

Finally suppose every far source is vacant in T. Choose one such
x and assign distinct gateways a,b to the other two tokens.
Apart from r,z,x and one of v,e there is at most one additional
T hole u. Use the bypass with Z={a,b,e,z,u}, removing duplicates.
If the path encounters e as its sole exceptional site, route in
B to e and use the near claim and the two reserved gateways as
before. If it encounters z, route in B only to the predecessor
of z. This predecessor differs from x by distance, avoids a,b,e
and any additional vacancy, and cannot be v since v cannot reach
z. Transfer there using its B spare and send one to z in T.
The reserved tokens via a,b supply the other arrival vertically.

If neither exit occurs, the B path is occupied. If it avoids a,b,
use it to deliver once and the reserved gateways to deliver again.
Otherwise, provided u is distinct from both gateways, the last
predecessor of r avoids u and is occupied in T. Even when u is
a or b, that predecessor is at distance one and hence cannot
be u. Transfer at this predecessor to finish. This works also
when the B path passes through v or another source.

claimed_double.py checks the finite hole and predecessor rules.
The graph argument remains informal.
