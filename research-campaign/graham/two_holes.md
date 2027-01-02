# Two holes without path multiplicity assumptions

OpenAI Codex. Informal theorem. At an eccentricity-at-most-three
root with n sufficient on the base graph, the prism test of
three_paths.md succeeds whenever the chosen D has two holes.
Combine with thin_rows.md for one hole. No extra local width
hypothesis is needed for either statement.

By thin_rows.md only a vacant exit z needs attention, with all
three tokens far and all shortest paths using z. Select a gateway
for each token. If all coincide use common_gateway.md. If all
differ, take a path to r avoiding z from one source. Truncate at
its last selected gateway and feed that gateway from the associated
source, or keep the original path if none. The other two tokens
send two to z for a second delivery.

We may therefore assume no common gateway and fix choices a,a,b.
Let x₁,x₂ be the sources using a and y the one using b. In
particular y is distinct from both xᵢ, since otherwise all could
use a. The xᵢ may coincide.

## Separation

There is a suffix S from one of a,b to r avoiding both z and
the other gateway. Indeed take a path from a avoiding z and
truncate at the last gateway. Write g for its initial gateway.

Deleting a,b separates each xᵢ from both z and r. Otherwise
follow a path avoiding a,b to the first of z,r or a site of S.
In the latter two cases continue to r and use the remaining
tokens through a and b to deliver via z. In the first case have
one remaining token use S via g and the other send the second
arrival at z via the other gateway. The paths consume disjoint
spares. In particular from x₁ there is a path P to b avoiding
a whose preterminal vertices all belong to the component of x₁
after deleting a,b. Take a path to r avoiding a and stop at b.
This component misses S and z.

## Reverse compression

If there is an extra pebble above D away from b after reverse
compression, relay it toward r along a path avoiding b, stopping
at the first of a,z or S. If at a, we have four there by sending
both a tokens, and two at b via the b token. If at z, send one
token via g along S and another via the other gateway to z.
If strictly inside S or at r, finish to r and deliver again
via a,b to z. These moves spend only spares outside the specified
tokens until the stopping point.

If the extra is at b, send the first a token along P to b and
the b token directly there. This gives four at b, and the other
a token gives two at a. In either four-and-two case use one pair
at g for S and the two other pairs to send two to z. Hence there
are no extras. We have B=D and T binary with four holes including
r,z since the two distinct gateways suffice for a delivery via z.

## Choosing a clean suffix

Apply the bypass fact of width_five.md to x₁ with Z the union of
a,b and the three nonroot T holes, omitting x₁ itself. This is at
most five sites. By separation the path must use a or b. Hence
the suffix from that gateway g to r avoids z, the other gateway
and all internal T holes. It cannot return to x₁ by simplicity.

If T has a spare at g, one token through g and its B spare transfer
there and start this suffix. If g is vacant and some token assigned
to g has an occupied T source, transfer it at its source and send
one to g in T. A second token assigned to g would suffice by vertical
transfer at g. For g=b there is only one assigned token, but the
first a token along P substitutes for the second, using the spare
at b. P misses the clean suffix by separation.

Suppose then that g and every assigned source are vacant in T.
For g=b the two additional holes are b,y. Transfer one a token
at its occupied source and use the T spare at a to send one to
z. The other a token and the b token supply two to z in B for
the second T arrival. For g=a both xᵢ must equal a single x.
The token from y goes to b, then along P backwards to x using
B spares. Together with one token at x and its spare this gives
four there, hence two vertically to T at x. Send one to T at a.
The last token at x uses the B spare at a to transfer there,
starting the clean suffix. P avoids a as required.

TwoHoles.lean checks the resource inequalities. two_holes.py
replays the allocations including relay paths. Neither certifies
the path extraction or the full prism theorem.
