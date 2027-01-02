# Two exits through an occupied direct gateway

OpenAI Codex. Informal refinement of prism_three_exits.md.
Use the same prism test, with just individual path packings.
At h=4 or 5 suppose a single-gateway token sees an occupied
gateway G with exactly two exits a,b. Then the test succeeds.
Both exits are empty or an immediate delivery works. No other
token can claim either through a different occupied gateway or
by a near pair, since the G token could match it for at most
six. This also excludes a near pair at G itself.

## Four holes

First suppose only a,b are empty exits. The third nonroot
hole Y blocks every singleton's packing to an occupied exit.
If Y is far there is at most one singleton by price six,
sending two pairs directly to Y. The other tokens would
require a second gateway, impossible. If Y is a gateway,
it leads to an occupied exit. A direct token there combines
with the singleton's packed path for six, so none exists.
All five tokens are therefore G-only. Use the one-column
argument of four_two.md with one modification. Both a and b
already get direct offers via G. Each singleton still has
a path via Y. The final proof is given below.

Suppose a,b,c are the three nonroot holes. Any near or
double claim at c combines with the G singleton's horizontal
offer to c. The remaining three tokens all use G since none
can offer c, yielding a second delivery. Thus direct types
are G, C or GC with C an occupied gateway to c. Even a
single such offer can choose a fixed C, and different donors
must agree there. Each C-only donor has a packed route to a
or b avoiding G, since the two horizontal routes use distinct
gateways.

When all five donors see G, use the final section of
four_universal.md. The T holes there follow directly. Three
direct offers cost seven at either a or b, and five offers
at c, direct or via singleton relays, suffice for a pair in D.
Thus r,a,b,c are T holes, and G is one too by three vertical
transfers. In the six-hole experiment a clean path to a or b
is matched by three direct receipts at G. For c only one
reserved singleton's horizontal offer to c is ever needed.
The choices of a or b in the individual packings play no role.

**Correction by OpenAI Codex.** The next paragraph is retained
as a record of the earlier argument. Its first matching step
uses the G spare, so the remaining three G tokens alone do
not suffice. Replace that case by prism_shared_four.md.
The one G-only case with at least two C-only tokens follows
by the indicated match and three C inputs. For a replacement
of the entire three-empty-exit argument, including mixed
offers without alternative paths at G, use prism_shared_mix.md
and its dependencies.

If just one C-only token exists, send it on its horizontal
path avoiding G, matching it with a direct G token at the
same exit. The remaining three G tokens still solve. Likewise
if just one G-only token exists and there is a C-only token,
match those two. The remaining three C tokens solve. Both
routings leave G and C spares for the indicated uses, since
the avoiding path cannot pass C or G.

This leaves at least two G-only and two C-only tokens.
A triple at one gateway forces binary T with six holes.
After removing any token at least one direct offer remains at
each exit. All four remaining tokens still offer every exit
directly or through a far relay. Rounding up after halving
relay inputs gives at least three gateway receipts, hence
a pair at each requested exit. This forces holes at r,a,b,c.
By the five-mark bypass in four_triangle.md every donor stands
at a T hole. Indeed every token shares a gateway with another,
allowing duplication of the prefix in D up to the sole interior
mark. There are only two free holes. Thus there is no mixed
token and the G-only and C-only tokens respectively occupy two
distinct sites X,Y. Transfer two C tokens vertically to Y and
follow the packed path to a or b avoiding G. Its relay cannot
be X since it sees another gateway. Its gateway and relay
therefore have T spares. For the matching pair in D use three
G tokens if present, otherwise two G tokens and the third C
token via that same avoiding path. This finishes the case.

## Five holes

Suppose a,b,c,d are empty exits. At most two tokens can offer
G. The remaining four tokens fill the slots at c,d exactly,
so there are two each at C,D and none can be near or double
claims or mixed. Neither G token can offer c,d. Thus both are
singletons and their packed alternatives to a,b via a gateway
other than G are excluded by price seven with the other G token.
Both must therefore offer C,D by price seven with the ordinary
donors. Split these two tokens to C,D as in five_split.md,
giving three receipts at each for two deliveries.

With two empty exits at least four tokens cannot directly offer
G, so see only vacant gateways. Two use a common vacant gateway,
solving via an occupied exit or matching the G singleton for
seven. With three empty exits a,b,c at most two tokens offer G
and at most two claim c. Thus at least two see only the sole
remaining hole Z, necessarily a vacant gateway. It must lead
only to c, and then no other token can claim c. All Z-only
tokens need horizontal routes to both a,b. Both routes have
to use G by price seven, contradicting their disjointness.

## The postponed two-empty-exit case

With five G-only tokens and a hole Y at a gateway, their packed
routes to occupied exits all end through Y. Choose any such
exit c of Y. Distinct far relays on two routes to Y solve
once via c and leave three G donors to solve again. Thus
all use a common far relay W, which cannot be a donor.
As in four_two.md, T is binary with six holes including
r,a,b,c,G. For c send three to W and then two to Y to give
the D pair at c. If W and Y both have T spares, put one
receipt on W in D and transfer there with its spare. Continue
in T via Y to c. The remaining four receipts at W in D still
supply two at Y, thus a pair at c for vertical transfer.

Hence the sixth T hole is W or Y, and all donors have T
spares. Each is suitable for the five-mark bypass argument
of four_two.md. In detail send one token vertically at its
source and follow the bypass up to its sole nonroot T hole.
With none the target is solved. For a,b,c three remaining
tokens supply a D pair for transfer. For G transfer one
other donor receipt there. For W transfer there with its D
spare, and for Y transfer two D receipts there using three
tokens through W. The bypass suffix finishes at r. This
uses no consistency between donors in their assignment of
a or b.

Run python3 -B prism_double_live.py for finite profile and
stock checks. The graph arguments remain informal.
