# Four Z-only donors, with the other two assigned to A and B

OpenAI Codex. Informal continuation of five_concentrate.md.
Suppose the two other donors can be assigned directly to occupied
gateways A and B at distinct exits a,b. Write them L and M
respectively. Suppose either the four Z-only tokens occupy at
least two source sites or one of L,M sees Z directly. Then
the prism solves.

Exclude price seven. As before the four Z-only donors each have
two packed horizontal alternatives through distinct far relays
to A and B. The indicated gateways are forced by the direct
offers of L and M. The binary target layer T with seven holes
is forced by four direct tokens at Z. Its holes include r,a,b,c:
four horizontal offers through any distribution of relays supply
at least two receipts and a direct token completes either A or B.

## Replace two direct tokens

L and M together can supply two receipts at Z without using
any direct Z-only tokens. If one sees Z use it directly and the
other via the reverse route of five_concentrate.md. Otherwise
choose two distinct Z-only source sites u,v. At each mark its
two packed relays to A and B. Choose distinct relay sites,
one at u and one at v, with different outgoing gateways.
Indeed try the A relay of u and B relay of v. If equal,
this site supports both gateways. Use it for B at u and use
the A relay of v for A. Reverse the resulting paths to go
from A and B via the chosen relays, then u and v, to Z.
Neither relay can itself be a Z-only source. Any coincidence
with an injecting L or M causes no conflict, since original
pairs are dispatched first and spares are separate. Loops
may be deleted on each walk.

Hence any two Z-only tokens can be spent on T while the other
two plus L and M put a pair on c in D. If Z is occupied in T,
failure needs four distinct source holes by six_vacant.md but
only three remain. Thus Z is empty in T and at most one of
the four tokens sits over a T spare after applying the correction
below. Call the two holes left X,Y.

For clarity, the two-token vertical test only excludes distinct
T-occupied source sites. A repeated T-occupied site would force
both remaining holes onto its packed alternatives by the
one-token argument below. Then all four Z-only tokens would
be there. This contradicts spread. For a concentrated source over a T spare use the following
argument instead. Both live direct paths must also be blocked.
For example if L,A have T spares then L goes vertically via A.
The other donor M sends an extra input to R by reversing via
B,S,P,R in D, shortening if M=S. Four X tokens sent through
R (here X=P) thus give five inputs and three receipts at A.
If M=R use its direct offer to A instead. The argument for
M,B is symmetric. Thus a relay blocker is its column's live
source. Apply four_barrier.md from the three-pair base test
onward and four_lift.md. Their clean-path exclusion holds
because P has a T spare, and after one vertical P move either
exit a,b has three horizontal and one direct offer or c has
three direct Z tokens plus a reverse live route. The
occupied-exit suffix argument uses no singleton assumption.

If both X,Y host Z-only tokens, A,B,L,M have T spares.
If both L and M see Z and have distinct sites, send both
vertically then through Z in T, leaving four direct tokens for D.
If L=M send one vertically via A and the other directly to A
with the four horizontal offers in D. Otherwise
say M does not see Z. Either M sees A or its only gateway is
B. In the latter case it has a packed horizontal alternative
to A by the usual price exclusion. Thus send L vertically
and via A in T, and the four Z-only tokens plus M in D to A.
One direct plus four horizontal or five horizontal offers give
at least three receipts even when all relays coincide.

If only X hosts Z-only tokens and one token sits over a T
spare, that token can go vertically and then by one of its two
packed alternatives in T. Only Y can block an internal site
before the exit, so one route survives. The remaining three
horizontal offers plus the corresponding direct donor give
three D receipts to the chosen gateway. This completes the
case with at least two distinct Z-only sources.

## All four at X with a direct extra offer to Z

Use the six-hole base experiment of six_vacant.md at X. If the
first reached exit has a D spare, a path avoiding Z costs one
X token, leaving three plus the direct extra offer to supply Z.
For a path through Z, use the disjointness argument at the end
of five_concentrate.md with the other live donor routed indirectly.
The direct extra offer leaves its source spare available.

Otherwise spend two X tokens copying a clean path into T. If
a base internal hole was used, supply its suffix as before:
Y has a D spare, while Z can take one X and the direct extra
offer. Use one X for the other clean path. If no internal hole
was used and the exit is c, use the same split through Z and
the clean path. For a or b the corresponding direct donor can
supply the designated gateway. When an ancestry path avoids
that gateway, send one X along it for the other arrival.
Otherwise the three internally disjoint paths to the gateway
allow the remaining two X tokens to complete the supply.

The separate graph case of all four at X with neither L nor M
seeing Z is still open here. four_spread.py checks only the
relay, stock and receipt cases. No formal graph claim.
