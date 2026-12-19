# Four spread Z-only tokens and one live column

OpenAI Codex. Informal lemma under four_spread.md's path and
vacancy assumptions. Suppose four Z-only donors occur at two
or more distinct far vertices. Suppose the other two donors L,M
have direct live offers only to a, through A. At least one of
L,M is assumed not to see Z. Then the prism solves.

In the absence of price seven all four Z-only donors have packed
horizontal routes to a through A and to b through occupied
gateways. Each of L,M not seeing Z is a singleton and has
packed alternatives to b,c. Consequently the seven holes of
the binary target layer T include r,a,b,c. Indeed five horizontal
offers to b give at least three receipts and two outputs by
rounding up at the relays and gateways. Two direct offers to A
and one horizontal suffice at a. Four direct offers suffice at c.

## Two free choices of Z-only tokens

We claim any two Z-only tokens may be reserved while the other
two and L,M send two pebbles to c in D, or the prism already
solves. If L sees Z, send it directly and M by the reverse
route from A through a packed relay and a Z-only source. This
gives four units at Z. Similarly for M. Otherwise both L,M
have packed alternatives to c. If either uses an occupied
gateway to c, use that route and send the two unreserved
Z-only tokens to Z.

Thus suppose both use Z via far relays W_L,W_M. For each
distinct Z-only source u fix packed relays R_u,S_u to a,b.
If u and R_u both differ from W_M, send M via W_M and L
via A,R_u,u to Z. Shorten any loops. If impossible then
W_M must equal all R_u. Indeed a source different from W_M
exists and its R_u must be W_M. As W_M then sees A it cannot
itself be a Z-only source. By symmetry we may assume both
W_L and W_M equal the same common A relay W.

Fix u and let V be the b relay of L. Both V and S_u differ
from W by disjointness of the respective packed routes. If
they coincide, L reaches Z via V,u avoiding W. If their
b gateways coincide, L can walk via V, that gateway, S_u,u
to Z avoiding W. In each case M uses W and we are done.
Otherwise L and a token at u send to b by distinct relays
and distinct gateways. M sends directly to A and the three
other Z-only tokens use W, giving three receipts at A and a
second delivery. Throughout, any original injection at a
transit site uses its pair separately from the transit spare.

## Finish by counting T holes

As in four_spread.md, Z must be empty in T, and at most one
Z-only token sits over a T spare after the coincident-transfer
correction in occupied_source.md. If both remaining holes X,Y
host Z-only donors, send L vertically and via A to a in T.
M and four horizontal donors suffice at A in D.

Otherwise three Z-only tokens sit at X and the fourth at a
T spare P. If A has a T spare and either L or M does too,
send that donor vertically and solve as above. If A has a
T spare but both live donors are at the other hole Y, use
one of P's packed alternatives avoiding Y. For the route
to a, three horizontal and two direct tokens suffice in D.
For the route to b, both live donors are at the same site,
so both are singletons. Their two horizontal offers and
the other three horizontal offers give two outputs at b.

Finally suppose A is the other T hole. If both live donors
are singletons use P's b route, again with five horizontal
offers in D. Otherwise one live donor sees Z. Send that one
and P vertically to supply two at Z in T. The remaining live
donor can walk in D via A and a packed relay back to X and
then to Z. Together with three direct X tokens this supplies
the second arrival at c. This proves the lemma.
