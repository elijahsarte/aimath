# The remaining singleton profile at four holes

OpenAI Codex. Informal proof under the assumptions of
four_almost.md. Assume all five donors are singletons with
direct profile A,A,B,B,C. As always the two offers to one exit
must use one gateway by price six. Each donor has packed offers
to the other two exits via distinct far relays. Write Z for
the C donor. We do not initially assume any common gateway
for the horizontal offers.

## The extra unit in reverse compression

An offer from Z to a together with both direct A tokens gives
a delivery costing at most eight. If the horizontal gateway
differs, only one direct offer is needed. Write B₀ for the
full opposite layer and T for the target layer. The reverse
compression B₀+floor(T/2) contains D. Any delivery in D at
price eight solves twice in that compression if its mass is
at least n+8. Thus the compression has at most one unit beyond
D of mass n+6.

Suppose there is one extra unit. Any delivery at price seven in
the compression suffices by reserving n. The extra unit cannot
be at r or an exit, since the three empty exits all have direct
offers. At a gateway the extra unit would form a pair with its
D spare. For a gateway different from A,B,C use its exit
spare or combine with the direct offer at its exit. At A,B
supplement the pair by both direct receipts. At C use the Z
receipt and one packed horizontal receipt, at total cost seven
or less. If that offer goes to a different gateway, use Z
and the horizontal offer alone.

Thus the extra unit forms a sixth pair at a far site F,
using the D spare there. A gateway other than A,B,C solves
through an occupied exit or by matching a direct offer.
Seeing A or B gives three direct inputs at that gateway,
solving for seven. Hence F sees only C and is a singleton
site too. Take the packed routes of Z and F to a,b. All use
A,B respectively by price seven, since a different gateway
matches a direct input. Their far relays are distinct from F
since F sees only C.

Choose distinct relays, one for the a route of Z and one for
the b route of F. If the initial choices coincide, that shared
relay can instead serve b from Z and the other relay at F
can serve a. These two horizontal offers use separate spares.
With two direct inputs at each gateway, A and B each send two
to their exit. This solves twice in the reverse compression,
even if F is Z or a relay hosts a direct donor.

## Occupied relays force a triangle

We are left with B₀=D and binary T with six holes. The root
and a,b,c are empty in T by the five-offer calculation of
four_two_columns.md. Removing any A or B donor still leaves
at least one direct input to each exit among four offers, so
the five-mark bypass of four_triangle.md forces all A and B
donors onto T holes. Thus A donors coincide at X and B donors
at Y. These exhaust the holes.

Every chosen relay to a must be X. Indeed any other such
relay has a T spare since Y sees only B. Transfer one receipt
there with the D spare and follow its gateway to a in T.
The remaining two direct offers and two horizontal offers
still reach a twice in D, even with one depleted relay.
Thus all horizontal a offers go through X, and similarly
all horizontal b offers through Y. It follows that X,Y,Z
are pairwise adjacent. They need no further exclusivity
beyond their single gateways.

## A base experiment on two of the three sites

No path from the triangle to an occupied first exit in D is
possible. Otherwise take its suffix from the last marked site
among X,Y,Z,A,B,C. Use a corresponding donor pair in D,
going directly to its gateway if that is the last mark, and
follow the suffix to deliver. For a second delivery choose
the other doubled column if a doubled donor was used, and
either one otherwise. Send both its direct pairs and use one
other token via that column's source spare. All these spares
were avoided by the suffix.

Any path from the triangle to a as first exit must hit A.
Otherwise again start at the last mark. The final predecessor
is an unmarked gateway. Use the D path, transferring there
with its D spare, and use the T spare there to reach a.
The other four tokens still contain at least one direct A
offer. The others route through X, whose D spare is intact
even when the token used on the path started at X. Thus
three gateway receipts give a D pair at a. Likewise every
path to b as first exit must hit B.

Put singles off r,a,b,c,A,B in the base and add two pairs
at X and one at Y. This has mass n. Stop at the first pair
on an exit and take acyclic traveling-unit ancestry. If the
exit is a then every ancestry path uses A. Two output units
from A are required, since no other vertex on the suffix
can increase the number of traveling units. Without a base
spare at A that would need four input units from at most
three starting pairs. The same excludes b. Hence the first
pair occurs at c. Replay it in D, which has all base spares,
and transfer it. The unused Z token transfers at Z and
uses the T spares at Z,C for the second arrival.

This concludes the h=4 singleton-only case together with
four_two_columns.md and its cited reductions. The triangle
argument adapts five_triangle.md. No test of the internal
routes to c is needed after the base pair is forced there.
The checks in four_last_singletons.py concern local receipts,
relay assignments and the six-hole count. No Lean theorem
about these graph arguments is claimed.
